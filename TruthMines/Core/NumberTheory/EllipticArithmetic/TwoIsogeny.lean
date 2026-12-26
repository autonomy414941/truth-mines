module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import TruthMines.Core.NumberTheory.SingleFold.DescentMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FiniteFieldPoints

/-!
# Explicit Vélu `2`-isogeny, Kummer descent exactness, and local Euler invariance

For an elliptic curve with a rational `2`-torsion point written in Silverman's
normal form
`E_{a, b} : y² = x³ + a x² + b x`
over any field `K` of characteristic `≠ 2` (`b ≠ 0`, `a² - 4 b ≠ 0`), this
module formalizes:

* **Explicit Vélu `2`-isogeny and dual `2`-isogeny** (Silverman, *The Arithmetic
  of Elliptic Curves*, 2nd ed., GTM 106, Ch. III §4.5 and Ch. X §4, Prop. 4.9):
  the codomain curve `twoIsogenyCodomain K a b`
  (`E'_{a, b} : Y² = X³ - 2 a X² + (a² - 4 b) X`), the additive group
  homomorphism `twoIsogenyHom : E_{a, b}(K) →+ E'_{a, b}(K)` with kernel
  `{0, (0, 0)}` (`mem_ker_twoIsogenyHom_iff`), and the dual `2`-isogeny
  `dualTwoIsogenyHom : E'_{a, b}(K) →+ E_{a, b}(K)` satisfying
  `φ̂ ∘ φ = [2]` (`dualTwoIsogenyHom_comp_twoIsogenyHom`) and
  `φ ∘ φ̂ = [2]` (`twoIsogenyHom_comp_dualTwoIsogenyHom`). Note that `twoIsogenyY`
  uses `Y(x, y) = y (1 - b / x²)`, which differs from Silverman's formula
  `y (b - x²) / x²` by `[-1]`; the dual `2`-isogeny carries the corresponding
  sign flip, so both compositions equal `[2]` and all kernels and images agree.
* **Exact Kummer descent sequence by `2`-isogeny** (Silverman, GTM 106, Ch. X §4,
  Prop. 4.9): the connecting homomorphisms
  `twoIsogenyKummerHom : E'_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
  and
  `dualTwoIsogenyKummerHom : E_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
  into the existing Core square-class quotient `SingleFold.Descent.Classes K`
  (`Kˣ ⧸ (powMonoidHom 2).range`), together with exactness in both directions:
  `ker(δ_φ) = range(φ)` (`ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom`) and
  `ker(δ_{φ̂}) = range(φ̂)` (`ker_dualTwoIsogenyKummerHom_eq_range_dualTwoIsogenyHom`).
* **Finite-field point-count equality and Kummer surjectivity** (Silverman,
  GTM 106, Ch. V Exercise 5.4): over every finite field `F` of characteristic
  `≠ 2`, `#E'_{a, b}(F) = #E_{a, b}(F)` (`card_twoIsogenyCodomain_point_eq`),
  and both `twoIsogenyKummerHom` and `dualTwoIsogenyKummerHom` are surjective
  onto `Additive (SingleFold.Descent.Classes F)`
  (`twoIsogenyKummerHom_surjective_of_finite`,
  `dualTwoIsogenyKummerHom_surjective_of_finite`).
* **Local Hasse–Weil Euler polynomial invariance at good odd primes**
  (Silverman, GTM 106, Ch. V §2 and Exercise 5.4): over any discrete valuation
  ring `R` with finite residue field of characteristic `≠ 2`, if `b` and
  `a² - 4 b` are units in `R`, then `E'_{a, b}` and `E_{a, b}` have identical
  Mathlib local polynomials `localPolynomial R`
  (`localPolynomial_twoIsogeny_eq_of_good_odd`).
-/

@[expose] public section

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-! ## Section 1: Normal-form curves `E_{a, b}` and explicit Vélu `2`-isogeny -/

/-- Elliptic curve with a rational `2`-torsion point at `(0, 0)`:
`E_{a, b} : y² = x³ + a x² + b x`. -/
def twoIsogenyCurve (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := a
  a₃ := 0
  a₄ := b
  a₆ := 0

/-- Vélu `2`-isogeny codomain `E'_{a, b} : Y² = X³ - 2 a X² + (a² - 4 b) X`. -/
abbrev twoIsogenyCodomain (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve K :=
  twoIsogenyCurve K (-2 * a) (a ^ 2 - 4 * b)

@[simp] theorem twoIsogenyCurve_a₁ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₁ = 0 := rfl
@[simp] theorem twoIsogenyCurve_a₂ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₂ = a := rfl
@[simp] theorem twoIsogenyCurve_a₃ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₃ = 0 := rfl
@[simp] theorem twoIsogenyCurve_a₄ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₄ = b := rfl
@[simp] theorem twoIsogenyCurve_a₆ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₆ = 0 := rfl

theorem twoIsogenyCurve_delta (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [twoIsogenyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem twoIsogenyCurve_isElliptic {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).IsElliptic := by
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ : (twoIsogenyCurve K a b).Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hdisc
  exact ⟨Units.mk0 _ hΔ, rfl⟩

theorem twoIsogenyCodomain_isElliptic {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).IsElliptic := by
  refine twoIsogenyCurve_isElliptic h2 hdisc ?_
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [hid]
  exact mul_ne_zero h16 hb

theorem twoIsogenyCurve_equation_iff (K : Type*) [CommRing K] (a b x y : K) :
    (twoIsogenyCurve K a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twoIsogenyCurve]
  constructor <;> intro h <;> linear_combination h

theorem twoIsogenyCurve_nonsingular_iff {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (x y : K) :
    (twoIsogenyCurve K a b).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, twoIsogenyCurve_equation_iff]
  simp only [twoIsogenyCurve]
  refine ⟨fun h ↦ h.1, fun heq ↦ ⟨heq, ?_⟩⟩
  by_cases hy : y = 0
  · left
    intro hdx
    have hG : 3 * x ^ 2 + 2 * a * x + b = 0 := by linear_combination -hdx
    have hF0 : x * (x ^ 2 + a * x + b) = 0 := by
      rw [hy, zero_pow (by decide : 2 ≠ 0)] at heq
      linear_combination -heq
    rcases mul_eq_zero.mp hF0 with rfl | hF
    · simp at hG; exact hb hG
    · have hres : (3 * (x ^ 2 + a * x + b) - (3 * x ^ 2 + 2 * a * x + b)) *
          (3 * (x ^ 2 + a * x + b) - (3 * x ^ 2 + 2 * a * x + b) + a ^ 2 - 4 * b) -
          a ^ 2 * (x ^ 2 + a * x + b) = b * (a ^ 2 - 4 * b) := by ring
      rw [hF, hG] at hres
      have h0 : b * (a ^ 2 - 4 * b) = 0 := by linear_combination -hres
      exact mul_ne_zero hb hdisc h0
  · right
    intro hy_eq
    have : (2 : K) * y = 0 := by linear_combination hy_eq
    exact mul_ne_zero h2 hy this

@[simp]
theorem twoIsogenyCurve_negY (K : Type*) [CommRing K] (a b x y : K) :
    (twoIsogenyCurve K a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, twoIsogenyCurve]

/-- The distinguished rational `2`-torsion point `T = (0, 0)` on `twoIsogenyCurve K a b`. -/
def twoIsogenyOrigin {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point :=
  Point.some 0 0 ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc 0 0).mpr (by ring))

theorem twoIsogenyPoint_eq_origin_of_x_eq_zero {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x = 0) :
    (Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) =
      twoIsogenyOrigin h2 hb hdisc := by
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  subst hx
  have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
  subst hy
  rfl

theorem twoIsogenyOrigin_add_self {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyOrigin h2 hb hdisc + twoIsogenyOrigin h2 hb hdisc = 0 := by
  dsimp [twoIsogenyOrigin]
  exact Point.add_of_Y_eq rfl (by simp)

/-- Vélu `2`-isogeny `X`-coordinate `X(x) = x + a + b / x`. -/
def twoIsogenyX {K : Type*} [Field K] (a b x : K) : K :=
  x + a + b / x

/-- Vélu `2`-isogeny `Y`-coordinate `Y(x, y) = y * (1 - b / x ^ 2)`.
This is the negative of Silverman's formula `y * (b - x ^ 2) / x ^ 2` (so `twoIsogenyHom`
differs from Silverman's map by `[-1]`, with the dual flipped correspondingly). -/
def twoIsogenyY {K : Type*} [Field K] (b x y : K) : K :=
  y * (1 - b / x ^ 2)

theorem twoIsogenyCodomain_nonsingular_of_point {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hx : x ≠ 0) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (twoIsogenyCodomain K a b).toAffine.Nonsingular
      (twoIsogenyX a b x) (twoIsogenyY b x y) := by
  have hb' : a ^ 2 - 4 * b ≠ 0 := hdisc
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  rw [twoIsogenyCurve_nonsingular_iff h2 hb' hdisc']
  dsimp [twoIsogenyX, twoIsogenyY]
  field_simp [hx]
  rw [heq]
  ring

/-- Underlying map of the Vélu `2`-isogeny `E_{a, b}(K) → E'_{a, b}(K)`. -/
def twoIsogenyFun {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point → (twoIsogenyCodomain K a b).toAffine.Point
  | 0 => 0
  | Point.some x y hns =>
      if hx : x = 0 then 0
      else Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
        (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx
          ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns))

@[simp]
theorem twoIsogenyFun_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyFun h2 hb hdisc 0 = 0 := rfl

@[simp]
theorem twoIsogenyFun_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyFun h2 hb hdisc (twoIsogenyOrigin h2 hb hdisc) = 0 := by
  simp [twoIsogenyOrigin, twoIsogenyFun]

theorem twoIsogenyFun_some_of_ne_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    twoIsogenyFun h2 hb hdisc (Point.some x y hns) =
      Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
        (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx
          ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns)) := by
  simp [twoIsogenyFun, hx]

theorem twoIsogenyFun_neg {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (-P) = -twoIsogenyFun h2 hb hdisc P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenyFun h2 hb hdisc (-0) = -twoIsogenyFun h2 hb hdisc 0
    simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx]
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hnegT, twoIsogenyFun_origin, neg_zero]
    · have hns_neg : (twoIsogenyCurve K a b).toAffine.Nonsingular x (-y) := by
        simpa [twoIsogenyCurve_negY] using
          ((twoIsogenyCurve K a b).toAffine.nonsingular_neg x y).mpr hns
      have hnegP : -(Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) =
          Point.some x (-y) hns_neg := by
        rw [Point.neg_some]
        simp only [twoIsogenyCurve_negY]
      rw [hnegP, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns_neg hx,
        twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx, Point.neg_some]
      simp only [twoIsogenyCurve_negY, Point.some.injEq, true_and]
      dsimp [twoIsogenyY]
      ring

private theorem add_origin_coords {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ hns' : (twoIsogenyCurve K a b).toAffine.Nonsingular (b / x) (-y * b / x ^ 2),
      (Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) +
        twoIsogenyOrigin h2 hb hdisc = Point.some (b / x) (-y * b / x ^ 2) hns' := by
  set E := (twoIsogenyCurve K a b).toAffine
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  have hns0 : E.Nonsingular 0 0 :=
    (twoIsogenyCurve_nonsingular_iff h2 hb hdisc 0 0).mpr (by ring)
  have hadd := Point.add_of_X_ne (W := E) (h₁ := hns) (h₂ := hns0) hx
  let ℓ := E.slope x 0 y 0
  have hℓ : ℓ = y / x := by
    dsimp [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    field_simp [hx]
    ring
  have hx' : E.addX x 0 ℓ = b / x := by
    simp only [WeierstrassCurve.Affine.addX, E, twoIsogenyCurve, hℓ]
    field_simp [hx]
    linear_combination heq
  have hy' : E.addY x 0 y ℓ = -y * b / x ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx', hℓ,
      twoIsogenyCurve_negY]
    field_simp [hx]
    ring
  have hns' : E.Nonsingular (b / x) (-y * b / x ^ 2) := by
    rw [← hx', ← hy']
    exact E.nonsingular_add hns hns0 (fun h ↦ hx h.1)
  refine ⟨hns', ?_⟩
  change Point.some x y hns + Point.some 0 0 hns0 = _
  rw [hadd]
  simp only [Point.some.injEq]
  exact ⟨hx', hy'⟩

theorem twoIsogenyFun_add_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenyFun h2 hb hdisc P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenyFun h2 hb hdisc (0 + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenyFun h2 hb hdisc 0
    rw [zero_add, twoIsogenyFun_origin, twoIsogenyFun_zero]
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx,
        twoIsogenyOrigin_add_self, twoIsogenyFun_zero, twoIsogenyFun_origin]
    · obtain ⟨hns', hsum⟩ := add_origin_coords h2 hb hdisc hns hx
      have hbx_ne : b / x ≠ 0 := div_ne_zero hb hx
      rw [hsum, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns' hbx_ne,
        twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
      simp only [Point.some.injEq]
      dsimp [twoIsogenyX, twoIsogenyY]
      constructor
      · field_simp [hx, hb]; ring
      · field_simp [hx, hb]; ring

private theorem vieta_twoIsogenyCurve {K : Type*} [Field K] [DecidableEq K] {a b x₁ x₂ y₁ y₂ : K}
    (h₁ : (twoIsogenyCurve K a b).toAffine.Equation x₁ y₁)
    (h₂ : (twoIsogenyCurve K a b).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (twoIsogenyCurve K a b).toAffine.negY x₂ y₂)) :
    let E := (twoIsogenyCurve K a b).toAffine
    let ℓ := E.slope x₁ x₂ y₁ y₂
    let m := y₁ - ℓ * x₁
    let x₃ := E.addX x₁ x₂ ℓ
    x₁ + x₂ + x₃ = ℓ ^ 2 - a ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m ∧
      x₁ * x₂ * x₃ = m ^ 2 := by
  let E := (twoIsogenyCurve K a b).toAffine
  let ℓ := E.slope x₁ x₂ y₁ y₂
  let m := y₁ - ℓ * x₁
  let x₃ := E.addX x₁ x₂ ℓ
  have hsum : x₁ + x₂ + x₃ = ℓ ^ 2 - a := by
    dsimp [x₃, WeierstrassCurve.Affine.addX, E, twoIsogenyCurve]
    ring
  have h0 := congrArg (Polynomial.eval 0) (E.addPolynomial_slope h₁ h₂ hxy)
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at h0
  simp only [Cubic.toPoly, eval_neg, eval_add, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X] at h0
  have hprod : x₁ * x₂ * x₃ = m ^ 2 := by
    dsimp [E, ℓ, m, x₃, twoIsogenyCurve] at h0 ⊢
    linear_combination -h0
  have hd0 := congrArg (Polynomial.eval 0) (E.derivative_addPolynomial_slope h₁ h₂ hxy)
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at hd0
  simp only [Cubic.toPoly, derivative_add, derivative_neg, derivative_mul,
    derivative_pow, derivative_C, derivative_X, eval_neg, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, eval_one, eval_zero] at hd0
  have hsym2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m := by
    dsimp [E, ℓ, m, x₃, twoIsogenyCurve] at hd0 ⊢
    linear_combination hd0
  exact ⟨hsum, hsym2, hprod⟩

private theorem collinear_image_line_identity {K : Type*} [Field K] {a b ℓ m x : K}
    (hx : x ≠ 0) (hm : m ≠ 0)
    (heq : (ℓ * x + m) ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    twoIsogenyY b x (ℓ * x + m) =
      ((ℓ * m - b) / m) * twoIsogenyX a b x + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
  dsimp [twoIsogenyX, twoIsogenyY]
  field_simp [hx, hm]
  linear_combination -b * heq

theorem twoIsogenyFun_double {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + P) =
      twoIsogenyFun h2 hb hdisc P + twoIsogenyFun h2 hb hdisc P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT; rw [twoIsogenyOrigin_add_self, twoIsogenyFun_zero, twoIsogenyFun_origin, add_zero]
  by_cases h2P0 : P + P = 0
  · have hPneg : P = -P := eq_neg_of_add_eq_zero_left h2P0
    have hφneg : twoIsogenyFun h2 hb hdisc P = -twoIsogenyFun h2 hb hdisc P := by
      conv_lhs => rw [hPneg, twoIsogenyFun_neg]
    rw [h2P0, twoIsogenyFun_zero, eq_comm, add_eq_zero_iff_eq_neg]
    exact hφneg
  by_cases h2PT : P + P = twoIsogenyOrigin h2 hb hdisc
  · have hPT_neg : P = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc P = (P + P) + (-P) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [h2PT, add_comm]
    have hφneg : twoIsogenyFun h2 hb hdisc P = -twoIsogenyFun h2 hb hdisc P := by
      calc twoIsogenyFun h2 hb hdisc P
          = twoIsogenyFun h2 hb hdisc (-P + twoIsogenyOrigin h2 hb hdisc) := by
              conv_lhs => rw [hPT_neg]
        _ = -twoIsogenyFun h2 hb hdisc P := by
              rw [twoIsogenyFun_add_origin, twoIsogenyFun_neg]
    rw [h2PT, twoIsogenyFun_origin, eq_comm, add_eq_zero_iff_eq_neg]
    exact hφneg
  rcases P with _ | ⟨x, y, hns⟩
  · exact (hP0 rfl).elim
  have hx : x ≠ 0 := fun hx0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  let E₂ := (twoIsogenyCodomain K a b).toAffine
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  have hy_neg : y ≠ E₁.negY x y := fun hy0 ↦ h2P0 (Point.add_of_Y_eq rfl hy0)
  have hy : y ≠ 0 := by
    rw [twoIsogenyCurve_negY] at hy_neg
    intro hy0; exact hy_neg (by rw [hy0, neg_zero])
  let ℓ := E₁.slope x x y y
  let m := y - ℓ * x
  let x₃ := E₁.addX x x ℓ
  let y₃ := E₁.addY x x y ℓ
  have h2P_eq : (Point.some x y hns : E₁.Point) + Point.some x y hns =
      Point.some x₃ y₃ (E₁.nonsingular_add hns hns (fun h ↦ hy_neg h.2)) :=
    Point.add_self_of_Y_ne hy_neg
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ h2PT <| by
    rw [h2P_eq]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨hv_sum, hv_sym2, hv_prod⟩ :=
    vieta_twoIsogenyCurve hns.1 hns.1 (fun h ↦ hy_neg h.2)
  change x + x + x₃ = ℓ ^ 2 - a at hv_sum
  change x * x + x * x₃ + x * x₃ = b - 2 * ℓ * m at hv_sym2
  change x * x * x₃ = m ^ 2 at hv_prod
  have hm : m ≠ 0 := by
    intro hm0
    have : x * x * x₃ = 0 := by rw [hv_prod, hm0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_ne_zero (mul_ne_zero hx hx) hx₃ this
  have hℓ_val : ℓ = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    dsimp [ℓ, E₁]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
    dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    congr 1 <;> ring
  have hm_val : 2 * y * m = -x * (x ^ 2 - b) := by
    dsimp [m]; rw [hℓ_val]; field_simp [h2, hy]; linear_combination 2 * heq
  have hxb_ne : x ^ 2 - b ≠ 0 := by
    intro hxb0
    have : 2 * y * m = 0 := by rw [hm_val, hxb0, mul_zero]
    exact mul_ne_zero (mul_ne_zero h2 hy) hm this
  let X₁ := twoIsogenyX a b x
  let Y₁ := twoIsogenyY b x y
  have hY₁_ne : Y₁ ≠ 0 := by
    dsimp [Y₁, twoIsogenyY]
    have h1 : 1 - b / x ^ 2 = (x ^ 2 - b) / x ^ 2 := by field_simp [hx]
    rw [h1]
    exact mul_ne_zero hy (div_ne_zero hxb_ne (pow_ne_zero 2 hx))
  have hY₁_neg : Y₁ ≠ E₂.negY X₁ Y₁ := by
    dsimp [E₂, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    intro h
    have : (2 : K) * Y₁ = 0 := by linear_combination h
    exact mul_ne_zero h2 hY₁_ne this
  let L := (ℓ * m - b) / m
  have hL_eq : E₂.slope X₁ X₁ Y₁ Y₁ = L := by
    dsimp [E₂]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY₁_neg]
    dsimp [E₂, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
      twoIsogenyCodomain, twoIsogenyCurve, X₁, Y₁, twoIsogenyX, twoIsogenyY]
    have h2y_ne : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have hL_sub : L = ℓ - b / m := by dsimp [L]; field_simp [hm]
    have hm_inv : b / m = -2 * y * b / (x * (x ^ 2 - b)) := by
      have hx_xb_ne : x * (x ^ 2 - b) ≠ 0 := mul_ne_zero hx hxb_ne
      rw [div_eq_div_iff hm hx_xb_ne]
      linear_combination b * hm_val
    rw [hL_sub, hm_inv, hℓ_val]
    have hden_eq : y * (1 - b / x ^ 2) - (-(y * (1 - b / x ^ 2)) - 0 * (x + a + b / x) - 0) =
        (2 * y * (x ^ 2 - b)) / x ^ 2 := by
      field_simp [hx]; ring
    rw [hden_eq]
    have h2yxb : 2 * y * (x ^ 2 - b) ≠ 0 := mul_ne_zero h2y_ne hxb_ne
    have hxxb : x * (x ^ 2 - b) ≠ 0 := mul_ne_zero hx hxb_ne
    field_simp [h2y_ne, hx, h2yxb, hxxb]
    ring_nf
    rw [heq]
    ring
  have hX₃_eq : twoIsogenyX a b x₃ = E₂.addX X₁ X₁ L := by
    have hsum_X : X₁ + X₁ + twoIsogenyX a b x₃ = L ^ 2 - (-2 * a) := by
      dsimp [X₁, twoIsogenyX, L]
      have hsym_div : (x * x + x * x₃ + x * x₃) / (x * x * x₃) = (b - 2 * ℓ * m) / m ^ 2 := by
        rw [hv_sym2, hv_prod]
      have hfrac : b / x + b / x + b / x₃ = b * ((x * x + x * x₃ + x * x₃) / (x * x * x₃)) := by
        field_simp [hx, hx₃]; ring
      calc (x + a + b / x) + (x + a + b / x) + (x₃ + a + b / x₃)
          = (x + x + x₃) + 3 * a + (b / x + b / x + b / x₃) := by ring
        _ = (ℓ ^ 2 - a) + 3 * a + b * ((b - 2 * ℓ * m) / m ^ 2) := by
              rw [hv_sum, hfrac, hsym_div]
        _ = ((ℓ * m - b) / m) ^ 2 - (-2 * a) := by field_simp [hm]; ring
    change twoIsogenyX a b x₃ = L ^ 2 + 0 * L - (-2 * a) - X₁ - X₁
    linear_combination hsum_X
  have hy₁_line : y = ℓ * x + m := by dsimp [m]; ring
  have hy₃_neg_eq : -y₃ = ℓ * x₃ + m := by
    dsimp [y₃, m, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, E₁, twoIsogenyCurve]
    change -( -(ℓ * (x₃ - x) + y) - 0 * x₃ - 0) = ℓ * x₃ + (y - ℓ * x)
    ring
  have hns₃ := E₁.nonsingular_add hns hns (fun h ↦ hy_neg h.2)
  have heq₃ : (ℓ * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by
    rw [← hy₃_neg_eq, neg_sq]
    exact (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₃ y₃).mp hns₃
  have hY₁_line : Y₁ = L * X₁ + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
    dsimp [Y₁]
    conv_lhs => rw [hy₁_line]
    exact collinear_image_line_identity hx hm (hy₁_line ▸ heq)
  have hY₃_line : twoIsogenyY b x₃ (-y₃) =
      L * twoIsogenyX a b x₃ + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
    rw [hy₃_neg_eq]
    exact collinear_image_line_identity hx₃ hm heq₃
  have hY₃_eq : twoIsogenyY b x₃ y₃ = E₂.addY X₁ X₁ Y₁ L := by
    have hnegY₃ : twoIsogenyY b x₃ y₃ = -twoIsogenyY b x₃ (-y₃) := by
      dsimp [twoIsogenyY]; ring
    rw [hnegY₃, hY₃_line, hX₃_eq]
    change -(L * E₂.addX X₁ X₁ L + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m) =
      -(L * (E₂.addX X₁ X₁ L - X₁) + Y₁) - 0 * E₂.addX X₁ X₁ L - 0
    linear_combination hY₁_line
  rw [h2P_eq, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₃ hx₃,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx, Point.add_self_of_Y_ne hY₁_neg]
  simp only [Point.some.injEq]
  rw [hL_eq]
  exact ⟨hX₃_eq, hY₃_eq⟩

theorem twoIsogenyFun_add {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + Q) =
      twoIsogenyFun h2 hb hdisc P + twoIsogenyFun h2 hb hdisc Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT
    rw [add_comm, twoIsogenyFun_add_origin, twoIsogenyFun_origin, zero_add]
  by_cases hQT : Q = twoIsogenyOrigin h2 hb hdisc
  · subst hQT
    rw [twoIsogenyFun_add_origin, twoIsogenyFun_origin, add_zero]
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, twoIsogenyFun_zero, twoIsogenyFun_neg, add_neg_cancel]
  by_cases hPQT : P + Q = twoIsogenyOrigin h2 hb hdisc
  · have hQeq : Q = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc Q = -P + (P + Q) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [hPQT]
    rw [hPQT, hQeq, twoIsogenyFun_origin, twoIsogenyFun_add_origin,
      twoIsogenyFun_neg, add_neg_cancel]
  by_cases hQP : Q = P
  · rw [hQP]; exact twoIsogenyFun_double h2 hb hdisc P
  by_cases hQPT : Q = P + twoIsogenyOrigin h2 hb hdisc
  · rw [hQPT]
    have hassoc : P + (P + twoIsogenyOrigin h2 hb hdisc) =
        (P + P) + twoIsogenyOrigin h2 hb hdisc := by abel
    rw [hassoc, twoIsogenyFun_add_origin, twoIsogenyFun_add_origin, twoIsogenyFun_double]
  rcases P with _ | ⟨x₁, y₁, hns₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hns₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₁ h0)
  have hx₂ : x₂ ≠ 0 := fun h0 ↦ hQT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₂ h0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  let E₂ := (twoIsogenyCodomain K a b).toAffine
  have heq₁ := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₁ y₁).mp hns₁
  have heq₂ := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₂ y₂).mp hns₂
  have hx₁₂ : x₁ ≠ x₂ := by
    intro hxeq
    subst hxeq
    have hy_sq : y₁ ^ 2 = y₂ ^ 2 := heq₁.trans heq₂.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyeq | hyneg
    · subst hyeq; exact hQP rfl
    · refine hPQ0 (Point.add_of_Y_eq rfl ?_)
      rw [twoIsogenyCurve_negY, hyneg]
  have hxprod_ne_b : x₁ * x₂ - b ≠ 0 := by
    intro hprod0
    have hxb : x₂ = b / x₁ := by
      rw [eq_div_iff hx₁]
      linear_combination hprod0
    obtain ⟨hnsT, hPT_sum⟩ := add_origin_coords h2 hb hdisc hns₁ hx₁
    have heqT := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc (b / x₁) (-y₁ * b / x₁ ^ 2)).mp hnsT
    have hy_sq : y₂ ^ 2 = (-y₁ * b / x₁ ^ 2) ^ 2 := by
      rw [hxb] at heq₂
      exact heq₂.trans heqT.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyeq | hyneg
    · refine hQPT ?_
      rw [hPT_sum]
      simp only [Point.some.injEq]
      exact ⟨hxb, hyeq⟩
    · refine hPQT ?_
      have hQ_neg : (Point.some x₂ y₂ hns₂ : E₁.Point) =
          -(Point.some (b / x₁) (-y₁ * b / x₁ ^ 2) hnsT) := by
        rw [Point.neg_some]
        simp only [E₁, twoIsogenyCurve_negY, Point.some.injEq]
        exact ⟨hxb, by linear_combination hyneg⟩
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hQ_neg, ← hPT_sum, neg_add, add_neg_cancel_left, hnegT]
  let ℓ := E₁.slope x₁ x₂ y₁ y₂
  let m := y₁ - ℓ * x₁
  let x₃ := E₁.addX x₁ x₂ ℓ
  let y₃ := E₁.addY x₁ x₂ y₁ ℓ
  have hPQ_eq : (Point.some x₁ y₁ hns₁ : E₁.Point) + Point.some x₂ y₂ hns₂ =
      Point.some x₃ y₃ (E₁.nonsingular_add hns₁ hns₂ (fun h ↦ hx₁₂ h.1)) :=
    Point.add_of_X_ne hx₁₂
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ hPQT <| by
    rw [hPQ_eq]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨hv_sum, hv_sym2, hv_prod⟩ :=
    vieta_twoIsogenyCurve hns₁.1 hns₂.1 (fun h ↦ hx₁₂ h.1)
  change x₁ + x₂ + x₃ = ℓ ^ 2 - a at hv_sum
  change x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m at hv_sym2
  change x₁ * x₂ * x₃ = m ^ 2 at hv_prod
  have hm : m ≠ 0 := by
    intro hm0
    have : x₁ * x₂ * x₃ = 0 := by rw [hv_prod, hm0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ this
  let X₁ := twoIsogenyX a b x₁
  let Y₁ := twoIsogenyY b x₁ y₁
  let X₂ := twoIsogenyX a b x₂
  let Y₂ := twoIsogenyY b x₂ y₂
  have hX₁₂ : X₁ ≠ X₂ := by
    intro hXeq
    have hdiff : X₁ - X₂ = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
      dsimp [X₁, X₂, twoIsogenyX]
      field_simp [hx₁, hx₂]
      ring
    have h0 : (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) = 0 := by rw [← hdiff, hXeq, sub_self]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁₂) hxprod_ne_b) (mul_ne_zero hx₁ hx₂) h0
  let L := (ℓ * m - b) / m
  let M := (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m
  have hy₁_line : y₁ = ℓ * x₁ + m := by dsimp [m]; ring
  have hy₂_line : y₂ = ℓ * x₂ + m := by
    dsimp [m, ℓ, E₁]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx₁₂]
    field_simp [sub_ne_zero.mpr hx₁₂]
    ring
  have hy₃_neg_line : -y₃ = ℓ * x₃ + m := by
    dsimp [y₃, m, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, E₁, twoIsogenyCurve]
    change -( -(ℓ * (x₃ - x₁) + y₁) - 0 * x₃ - 0) = ℓ * x₃ + (y₁ - ℓ * x₁)
    ring
  have hns₃ := E₁.nonsingular_add hns₁ hns₂ (fun h ↦ hx₁₂ h.1)
  have heq₃ : (ℓ * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by
    rw [← hy₃_neg_line, neg_sq]
    exact (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₃ y₃).mp hns₃
  have hY₁_line : Y₁ = L * X₁ + M := by
    dsimp [Y₁, L, M]
    conv_lhs => rw [hy₁_line]
    exact collinear_image_line_identity hx₁ hm (hy₁_line ▸ heq₁)
  have hY₂_line : Y₂ = L * X₂ + M := by
    dsimp [Y₂, L, M]
    conv_lhs => rw [hy₂_line]
    exact collinear_image_line_identity hx₂ hm (hy₂_line ▸ heq₂)
  have hY₃_line : twoIsogenyY b x₃ (-y₃) = L * twoIsogenyX a b x₃ + M := by
    dsimp [L, M]
    rw [hy₃_neg_line]
    exact collinear_image_line_identity hx₃ hm heq₃
  have hL_eq : E₂.slope X₁ X₂ Y₁ Y₂ = L := by
    dsimp [E₂]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX₁₂, hY₁_line, hY₂_line]
    field_simp [sub_ne_zero.mpr hX₁₂]
    ring
  have hX₃_eq : twoIsogenyX a b x₃ = E₂.addX X₁ X₂ L := by
    have hsum_X : X₁ + X₂ + twoIsogenyX a b x₃ = L ^ 2 - (-2 * a) := by
      dsimp [X₁, X₂, twoIsogenyX, L]
      have hsym_div : (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) / (x₁ * x₂ * x₃) = (b - 2 * ℓ * m) / m ^ 2 := by
        rw [hv_sym2, hv_prod]
      have hfrac : b / x₁ + b / x₂ + b / x₃ =
          b * ((x₁ * x₂ + x₁ * x₃ + x₂ * x₃) / (x₁ * x₂ * x₃)) := by
        field_simp [hx₁, hx₂, hx₃]; ring
      calc (x₁ + a + b / x₁) + (x₂ + a + b / x₂) + (x₃ + a + b / x₃)
          = (x₁ + x₂ + x₃) + 3 * a + (b / x₁ + b / x₂ + b / x₃) := by ring
        _ = (ℓ ^ 2 - a) + 3 * a + b * ((b - 2 * ℓ * m) / m ^ 2) := by
              rw [hv_sum, hfrac, hsym_div]
        _ = ((ℓ * m - b) / m) ^ 2 - (-2 * a) := by field_simp [hm]; ring
    change twoIsogenyX a b x₃ = L ^ 2 + 0 * L - (-2 * a) - X₁ - X₂
    linear_combination hsum_X
  have hY₃_eq : twoIsogenyY b x₃ y₃ = E₂.addY X₁ X₂ Y₁ L := by
    have hnegY₃ : twoIsogenyY b x₃ y₃ = -twoIsogenyY b x₃ (-y₃) := by
      dsimp [twoIsogenyY]; ring
    rw [hnegY₃, hY₃_line, hX₃_eq]
    change -(L * E₂.addX X₁ X₂ L + M) =
      -(L * (E₂.addX X₁ X₂ L - X₁) + Y₁) - 0 * E₂.addX X₁ X₂ L - 0
    linear_combination hY₁_line
  rw [hPQ_eq, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₃ hx₃,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₁ hx₁,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₂ hx₂, Point.add_of_X_ne hX₁₂]
  simp only [Point.some.injEq]
  rw [hL_eq]
  exact ⟨hX₃_eq, hY₃_eq⟩

/-- **Vélu `2`-isogeny additive group homomorphism** over any field of characteristic `≠ 2`:
`φ : E_{a, b}(K) →+ E'_{a, b}(K)` (Silverman, GTM 106, Ch. III §4.5 and Ch. X §4, Prop. 4.9;
differs from Silverman's formula by `[-1]`, with `dualTwoIsogenyHom` flipped correspondingly so
`φ̂ ∘ φ = [2]`, `φ ∘ φ̂ = [2]`, kernels, and images are unchanged). -/
def twoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point →+ (twoIsogenyCodomain K a b).toAffine.Point where
  toFun := twoIsogenyFun h2 hb hdisc
  map_zero' := rfl
  map_add' := twoIsogenyFun_add h2 hb hdisc

/-- The kernel of `twoIsogenyHom` is `{0, (0, 0)}`. -/
theorem mem_ker_twoIsogenyHom_iff {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    P ∈ (twoIsogenyHom h2 hb hdisc).ker ↔ P = 0 ∨ P = twoIsogenyOrigin h2 hb hdisc := by
  constructor
  · intro hker
    change twoIsogenyFun h2 hb hdisc P = 0 at hker
    rcases P with _ | ⟨x, y, hns⟩
    · exact Or.inl rfl
    · by_cases hx : x = 0
      · exact Or.inr (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx)
      · rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx] at hker
        exact nomatch hker
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact twoIsogenyFun_origin h2 hb hdisc

/-! ## Section 2: Dual `2`-isogeny `φ̂ : E'_{a, b}(K) →+ E_{a, b}(K)` -/

/-- The coordinate scaling `(X', Y') ↦ (X' / 4, Y' / 8)` identifying the double Vélu codomain
`E''_{a, b}` with `E_{a, b}`. -/
def twoIsogenyHalfChange {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    VariableChange K :=
  ⟨(Units.mk0 (2 : K) h2)⁻¹, 0, 0, 0⟩

theorem twoIsogenyHalfChange_smul {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) :
    twoIsogenyHalfChange h2 • twoIsogenyCurve K a b =
      twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b) := by
  ext
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₁]
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₂]; ring
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₃]
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₄]; ring
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₆]

/-- **Dual Vélu `2`-isogeny additive group homomorphism** `φ̂ : E'_{a, b}(K) →+ E_{a, b}(K)`,
defined as `(X', Y') ↦ (X' / 4, Y' / 8)` composed with `twoIsogenyHom` on `E'_{a, b}`
(Silverman, GTM 106, Ch. X §4, Prop. 4.9). -/
def dualTwoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).toAffine.Point →+ (twoIsogenyCurve K a b).toAffine.Point :=
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)).toAddMonoidHom.comp
    ((affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine
        (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm)).toAddMonoidHom.comp
      (twoIsogenyHom h2 hdisc hdisc'))

/-- The kernel of `dualTwoIsogenyHom` is `{0, (0, 0)}`. -/
theorem mem_ker_dualTwoIsogenyHom_iff {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    Q ∈ (dualTwoIsogenyHom h2 hb hdisc).ker ↔
      Q = 0 ∨ Q = twoIsogenyOrigin h2 hdisc (by
        have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
        rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  unfold dualTwoIsogenyHom
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    map_eq_zero_iff _ (AddEquiv.injective _)]
  exact mem_ker_twoIsogenyHom_iff h2 hdisc hdisc' Q

/-- `φ̂(φ(P)) = 2 • P` for all `P ∈ E_{a, b}(K)`. -/
theorem dualTwoIsogenyHom_comp_twoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    dualTwoIsogenyHom h2 hb hdisc (twoIsogenyHom h2 hb hdisc P) = (2 : ℕ) • P := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  rcases P with _ | ⟨x, y, hns⟩
  · change dualTwoIsogenyHom h2 hb hdisc (twoIsogenyHom h2 hb hdisc 0) = (2 : ℕ) • 0
    simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx, two_nsmul,
        twoIsogenyOrigin_add_self]
      have horig0 : twoIsogenyHom h2 hb hdisc (twoIsogenyOrigin h2 hb hdisc) = 0 :=
        twoIsogenyFun_origin h2 hb hdisc
      rw [horig0, map_zero]
    · let E₁ := (twoIsogenyCurve K a b).toAffine
      have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
      by_cases hy : y = 0
      · have h2P0 : (2 : ℕ) • (Point.some x y hns : E₁.Point) = 0 := by
          rw [two_nsmul]
          refine Point.add_of_Y_eq rfl ?_
          rw [twoIsogenyCurve_negY, hy, neg_zero]
        have hX0 : twoIsogenyX a b x = 0 := by
          have hcub : x * (x ^ 2 + a * x + b) = 0 := by
            have h0 : x ^ 3 + a * x ^ 2 + b * x = 0 := by
              rw [← heq, hy, zero_pow (by decide : 2 ≠ 0)]
            linear_combination h0
          have hquad : x ^ 2 + a * x + b = 0 := (mul_eq_zero.mp hcub).resolve_left hx
          dsimp [twoIsogenyX]
          have hfrac : x + a + b / x = (x ^ 2 + a * x + b) / x := by field_simp [hx]
          rw [hfrac, hquad, zero_div]
        rw [h2P0]
        have hhom_eq : twoIsogenyHom h2 hb hdisc (Point.some x y hns) =
            twoIsogenyOrigin h2 hdisc hdisc' := by
          change twoIsogenyFun h2 hb hdisc (Point.some x y hns) = _
          rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
          exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc hdisc' _ hX0
        rw [hhom_eq]
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have horig2 : twoIsogenyHom h2 hdisc hdisc' (twoIsogenyOrigin h2 hdisc hdisc') = 0 :=
          twoIsogenyFun_origin h2 hdisc hdisc'
        rw [horig2, map_zero, map_zero]
      · have hX_eq : twoIsogenyX a b x = y ^ 2 / x ^ 2 := by
          dsimp [twoIsogenyX]
          field_simp [hx]
          linear_combination -heq
        have hX_ne : twoIsogenyX a b x ≠ 0 := by
          rw [hX_eq]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hy_neg : y ≠ E₁.negY x y := by
          rw [twoIsogenyCurve_negY]
          intro h
          have : (2 : K) * y = 0 := by linear_combination h
          exact mul_ne_zero h2 hy this
        rw [two_nsmul, Point.add_self_of_Y_ne hy_neg]
        have hhom_some : twoIsogenyHom h2 hb hdisc (Point.some x y hns) =
            Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq) :=
          twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx
        rw [hhom_some]
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have hhom2_some : twoIsogenyHom h2 hdisc hdisc'
            (Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq)) =
            Point.some (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
              (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y))
              (twoIsogenyCodomain_nonsingular_of_point h2 hdisc hdisc' hX_ne
                ((twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' _ _).mp
                  (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq))) :=
          twoIsogenyFun_some_of_ne_zero h2 hdisc hdisc'
            (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq) hX_ne
        rw [hhom2_some]
        change Point.some
          (variableChangeX (twoIsogenyHalfChange h2)
            (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x)))
          (variableChangeY (twoIsogenyHalfChange h2)
            (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
            (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y))) _ = _
        simp only [Point.some.injEq]
        have hslope : E₁.slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          dsimp [E₁]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
          dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
          congr 1 <;> ring
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = (2 : K) ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h2
        have h8 : (8 : K) ≠ 0 := by
          have : (8 : K) = (2 : K) ^ 3 := by norm_num
          rw [this]; exact pow_ne_zero 3 h2
        have haddX_val : E₁.addX x x (E₁.slope x x y y) = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
          rw [hslope]
          dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX, twoIsogenyCurve]
          have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
          have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
          field_simp [h2y, h4y2]
          rw [heq]
          ring
        constructor
        · rw [haddX_val, hX_eq]
          simp only [variableChangeX, twoIsogenyHalfChange, twoIsogenyX,
            Units.val_inv_eq_inv_val, Units.val_mk0]
          calc 2⁻¹ ^ 2 * (y ^ 2 / x ^ 2 + -2 * a + (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2)) + 0
              = ((y ^ 2) ^ 2 - 2 * a * x ^ 2 * y ^ 2 + (a ^ 2 - 4 * b) * x ^ 4) /
                  (4 * x ^ 2 * y ^ 2) := by
                field_simp [h2, h4, hx, hy]
                ring
            _ = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
                have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
                have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 hy2_ne
                have h4x2y2 : 4 * x ^ 2 * y ^ 2 ≠ 0 :=
                  mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hx)) hy2_ne
                rw [div_eq_div_iff h4x2y2 h4y2, heq]
                ring
        · change variableChangeY (twoIsogenyHalfChange h2)
              (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
              (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y)) =
            -((E₁.slope x x y y) * (E₁.addX x x (E₁.slope x x y y) - x) + y) -
              0 * E₁.addX x x (E₁.slope x x y y) - 0
          rw [haddX_val, hslope, hX_eq]
          simp only [variableChangeY, twoIsogenyHalfChange, twoIsogenyX, twoIsogenyY,
            Units.val_inv_eq_inv_val, Units.val_mk0]
          calc 2⁻¹ ^ 3 * (y * (1 - b / x ^ 2) * (1 - (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2) ^ 2)) +
                2⁻¹ ^ 2 * 0 * (y ^ 2 / x ^ 2 + -2 * a + (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2)) +
                0
              = ((x ^ 2 - b) * ((y ^ 2) ^ 2 - (a ^ 2 - 4 * b) * x ^ 4)) /
                  (8 * x ^ 2 * y ^ 3) := by
                field_simp [h2, h8, hx, hy]
                ring
            _ = (-((3 * x ^ 2 + 2 * a * x + b) * ((x ^ 2 - b) ^ 2 - 4 * x * y ^ 2) +
                  8 * (y ^ 2) ^ 2)) / (8 * y ^ 3) := by
                have hy3_ne : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
                have h8y3 : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 hy3_ne
                have h8x2y3 : 8 * x ^ 2 * y ^ 3 ≠ 0 :=
                  mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hx)) hy3_ne
                rw [div_eq_div_iff h8x2y3 h8y3, heq]
                ring
            _ = -((3 * x ^ 2 + 2 * a * x + b) / (2 * y) * ((x ^ 2 - b) ^ 2 / (4 * y ^ 2) - x) +
                  y) - 0 * ((x ^ 2 - b) ^ 2 / (4 * y ^ 2)) - 0 := by
                field_simp [h2, h4, h8, hy]
                ring

/-- `φ(φ̂(Q)) = 2 • Q` for all `Q ∈ E'_{a, b}(K)`. -/
theorem twoIsogenyHom_comp_dualTwoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    twoIsogenyHom h2 hb hdisc (dualTwoIsogenyHom h2 hb hdisc Q) = (2 : ℕ) • Q := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  have hcomm : ∀ R : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point,
      twoIsogenyHom h2 hb hdisc
        (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
          (affineCurveEqPointEquiv
            (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm) R)) =
      dualTwoIsogenyHom h2 hdisc hdisc' R := by
    intro R
    have hdisc'' : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) ≠ 0 := by
      have hid : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
          (2 : K) ^ 4 * (a ^ 2 - 4 * b) := by ring
      rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hdisc
    rcases R with _ | ⟨X', Y', hns'⟩
    · change twoIsogenyHom h2 hb hdisc
        (variableChangePointEquiv _ _ (affineCurveEqPointEquiv _ 0)) =
        dualTwoIsogenyHom h2 hdisc hdisc' 0
      rw [map_zero, map_zero, map_zero, map_zero]
    · by_cases hX' : X' = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc' hdisc'' hns' hX']
        have hrhs0 : dualTwoIsogenyHom h2 hdisc hdisc' (twoIsogenyOrigin h2 hdisc' hdisc'') = 0 := by
          unfold dualTwoIsogenyHom
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
          have horig : twoIsogenyHom h2 hdisc' hdisc'' (twoIsogenyOrigin h2 hdisc' hdisc'') = 0 :=
            twoIsogenyFun_origin h2 hdisc' hdisc''
          rw [horig, map_zero, map_zero]
        rw [hrhs0]
        have hvc_some : ∀ {C : VariableChange K} {W : WeierstrassCurve K} {u v : K}
            (hns_uv : (C • W).toAffine.Nonsingular u v),
            variableChangePointEquiv C W (Point.some u v hns_uv) =
              Point.some (variableChangeX C u) (variableChangeY C u v)
                ((variableChange_nonsingular_iff C W u v).mp hns_uv) := fun _ ↦ rfl
        let P₀ : (twoIsogenyCurve K a b).toAffine.Point :=
          variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
            (affineCurveEqPointEquiv
              (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm)
              (twoIsogenyOrigin h2 hdisc' hdisc''))
        have hP₀ : P₀ = twoIsogenyOrigin h2 hb hdisc := by
          dsimp [P₀, twoIsogenyOrigin, affineCurveEqPointEquiv]
          rw [hvc_some]
          simp [variableChangeX, variableChangeY, twoIsogenyHalfChange]
        change twoIsogenyHom h2 hb hdisc P₀ = 0
        rw [hP₀]
        exact twoIsogenyFun_origin h2 hb hdisc
      · have hvc_some : ∀ {C : VariableChange K} {W : WeierstrassCurve K} {u v : K}
            (hns_uv : (C • W).toAffine.Nonsingular u v),
            variableChangePointEquiv C W (Point.some u v hns_uv) =
              Point.some (variableChangeX C u) (variableChangeY C u v)
                ((variableChange_nonsingular_iff C W u v).mp hns_uv) := fun _ ↦ rfl
        have hx_scaled_ne : variableChangeX (twoIsogenyHalfChange h2) X' ≠ 0 := by
          simp only [variableChangeX, twoIsogenyHalfChange, Units.val_inv_eq_inv_val,
            Units.val_mk0, add_zero]
          exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2)) hX'
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have hhom_R : twoIsogenyHom h2 hdisc' hdisc'' (Point.some X' Y' hns') =
            Point.some (twoIsogenyX (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) X')
              (twoIsogenyY ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) X' Y')
              (twoIsogenyCodomain_nonsingular_of_point h2 hdisc' hdisc'' hX'
                ((twoIsogenyCurve_nonsingular_iff h2 hdisc' hdisc'' X' Y').mp hns')) :=
          twoIsogenyFun_some_of_ne_zero h2 hdisc' hdisc'' hns' hX'
        rw [hhom_R]
        change twoIsogenyHom h2 hb hdisc
            (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
              (Point.some X' Y' _)) =
          variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCodomain K a b)
            (Point.some _ _ _)
        rw [hvc_some, hvc_some]
        let hns_sc := (variableChange_nonsingular_iff (twoIsogenyHalfChange h2)
          (twoIsogenyCurve K a b) X' Y').mp
            (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm ▸ hns')
        have hhom_L : twoIsogenyHom h2 hb hdisc
            (Point.some (variableChangeX (twoIsogenyHalfChange h2) X')
              (variableChangeY (twoIsogenyHalfChange h2) X' Y') hns_sc) =
            Point.some
              (twoIsogenyX a b (variableChangeX (twoIsogenyHalfChange h2) X'))
              (twoIsogenyY b (variableChangeX (twoIsogenyHalfChange h2) X')
                (variableChangeY (twoIsogenyHalfChange h2) X' Y'))
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx_scaled_ne
                ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc _ _).mp hns_sc)) :=
          twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns_sc hx_scaled_ne
        rw [hhom_L]
        simp only [Point.some.injEq, variableChangeX, variableChangeY, twoIsogenyHalfChange,
          Units.val_inv_eq_inv_val, Units.val_mk0, twoIsogenyX, twoIsogenyY]
        constructor
        · field_simp [h2, hX']; ring
        · field_simp [h2, hX']; ring
  unfold dualTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hcomm (twoIsogenyHom h2 hdisc hdisc' Q)]
  exact dualTwoIsogenyHom_comp_twoIsogenyHom h2 hdisc hdisc' Q

/-! ## Section 3: Exact Kummer descent sequence by `2`-isogeny -/

section KummerDescent

open SingleFold.Descent (Classes classOf classOf_one classOf_mul classOf_eq_one_iff
  classOf_square squareClass_self_mul)

private theorem classOf_eq_mul_of_triple_sq {K : Type*} [Field K] [DecidableEq K]
    {x₁ x₂ x₃ w : K} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0)
    (hsq : x₁ * x₂ * x₃ = w ^ 2) :
    classOf x₃ = classOf x₁ * classOf x₂ := by
  have hprod : classOf x₁ * classOf x₂ * classOf x₃ = 1 := by
    rw [← classOf_mul h₁ h₂, ← classOf_mul (mul_ne_zero h₁ h₂) h₃, hsq, sq, classOf_square]
  calc classOf x₃
      = (classOf x₁ * classOf x₂ * (classOf x₁ * classOf x₂)) * classOf x₃ := by
          rw [squareClass_self_mul, one_mul (M := Classes K)]
    _ = (classOf x₁ * classOf x₂) * (classOf x₁ * classOf x₂ * classOf x₃) :=
          mul_assoc (G := Classes K) _ _ _
    _ = (classOf x₁ * classOf x₂) * 1 := by rw [hprod]
    _ = classOf x₁ * classOf x₂ := mul_one (M := Classes K) _

/-- Underlying Kummer map `δ_{a, b} : E_{a, b}(K) → Kˣ / (Kˣ)²` (`0 ↦ 1`, `(0, 0) ↦ [b]`,
`(x, y) ↦ [x]` for `x ≠ 0`), valued in `SingleFold.Descent.Classes K`. -/
def twoIsogenySelfKummerFun {K : Type*} [Field K] [DecidableEq K] {a b : K} :
    (twoIsogenyCurve K a b).toAffine.Point → Classes K
  | 0 => 1
  | Point.some x _ _ => if x = 0 then classOf b else classOf x

@[simp]
theorem twoIsogenySelfKummerFun_zero {K : Type*} [Field K] [DecidableEq K] {a b : K} :
    twoIsogenySelfKummerFun (a := a) (b := b) 0 = 1 := rfl

private theorem twoIsogenySelfKummerFun_neg {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun (-P) = twoIsogenySelfKummerFun P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenySelfKummerFun (-0) = twoIsogenySelfKummerFun (a := a) (b := b) 0; simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx]
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hnegT]
    · rw [Point.neg_some]
      simp [twoIsogenySelfKummerFun, hx]

private theorem twoIsogenySelfKummerFun_add_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun (P + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenySelfKummerFun P * twoIsogenySelfKummerFun (twoIsogenyOrigin h2 hb hdisc) := by
  have hT : twoIsogenySelfKummerFun (twoIsogenyOrigin h2 hb hdisc) = classOf b := by
    simp [twoIsogenyOrigin, twoIsogenySelfKummerFun]
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenySelfKummerFun (0 + _) = twoIsogenySelfKummerFun (a := a) (b := b) 0 * _
    rw [zero_add, twoIsogenySelfKummerFun_zero, one_mul (M := Classes K)]
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx,
        twoIsogenyOrigin_add_self, squareClass_self_mul]
      rfl
    · obtain ⟨hns', hsum⟩ := add_origin_coords h2 hb hdisc hns hx
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      rw [hsum, hT]
      simp only [twoIsogenySelfKummerFun, hx, hbx, ↓reduceIte]
      refine classOf_eq_mul_of_triple_sq hx hb hbx (w := b) ?_
      field_simp [hx]

private theorem twoIsogenySelfKummerFun_add {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun (P + Q) =
      twoIsogenySelfKummerFun P * twoIsogenySelfKummerFun Q := by
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add, twoIsogenySelfKummerFun_zero, one_mul (M := Classes K)]
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [add_zero, twoIsogenySelfKummerFun_zero, mul_one (M := Classes K)]
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT
    rw [add_comm, twoIsogenySelfKummerFun_add_origin, mul_comm (G := Classes K)]
  by_cases hQT : Q = twoIsogenyOrigin h2 hb hdisc
  · subst hQT
    exact twoIsogenySelfKummerFun_add_origin h2 hb hdisc P
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, twoIsogenySelfKummerFun_neg h2 hb hdisc, squareClass_self_mul]
    rfl
  by_cases hPQT : P + Q = twoIsogenyOrigin h2 hb hdisc
  · have hQeq : Q = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc Q = -P + (P + Q) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [hPQT]
    rw [hPQT, hQeq, twoIsogenySelfKummerFun_add_origin,
      twoIsogenySelfKummerFun_neg h2 hb hdisc, ← mul_assoc (G := Classes K),
      squareClass_self_mul, one_mul (M := Classes K)]
  rcases P with _ | ⟨x₁, y₁, hns₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hns₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₁ h0)
  have hx₂ : x₂ ≠ 0 := fun h0 ↦ hQT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₂ h0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  have hxy : ¬(x₁ = x₂ ∧ y₁ = E₁.negY x₂ y₂) := fun ⟨hx_eq, hy_eq⟩ ↦
    hPQ0 (Point.add_of_Y_eq hx_eq hy_eq)
  let ℓ := E₁.slope x₁ x₂ y₁ y₂
  let x₃ := E₁.addX x₁ x₂ ℓ
  let y₃ := E₁.addY x₁ x₂ y₁ ℓ
  have hPQ_some : (Point.some x₁ y₁ hns₁ : E₁.Point) + Point.some x₂ y₂ hns₂ =
      Point.some x₃ y₃ (E₁.nonsingular_add hns₁ hns₂ hxy) := by
    by_cases hx_eq : x₁ = x₂
    · subst hx_eq
      have hy_ne : y₁ ≠ E₁.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 rfl hy_ne
      subst hy_eq
      exact Point.add_self_of_Y_ne hy_ne
    · exact Point.add_of_X_ne hx_eq
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ hPQT <| by
    rw [hPQ_some]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨_, _, hv_prod⟩ := vieta_twoIsogenyCurve hns₁.1 hns₂.1 hxy
  rw [hPQ_some]
  simp only [twoIsogenySelfKummerFun, hx₁, hx₂, hx₃, ↓reduceIte]
  exact classOf_eq_mul_of_triple_sq hx₁ hx₂ hx₃ hv_prod

/-- **Kummer connecting homomorphism for the dual `2`-isogeny**
`δ_{φ̂} : E_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
(`0 ↦ 1`, `(0, 0) ↦ [b]`, `(x, y) ↦ [x]`), Silverman, GTM 106, Ch. X §4, Prop. 4.9. -/
def dualTwoIsogenyKummerHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point →+ Additive (Classes K) where
  toFun P := Additive.ofMul (twoIsogenySelfKummerFun P)
  map_zero' := rfl
  map_add' P Q := by
    change Additive.ofMul (twoIsogenySelfKummerFun (P + Q)) =
      Additive.ofMul (twoIsogenySelfKummerFun P * twoIsogenySelfKummerFun Q)
    rw [twoIsogenySelfKummerFun_add h2 hb hdisc]

/-- **Kummer connecting homomorphism for the `2`-isogeny**
`δ_φ : E'_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
(`0 ↦ 1`, `(0, 0) ↦ [a² - 4 b]`, `(X, Y) ↦ [X]`), Silverman, GTM 106, Ch. X §4, Prop. 4.9. -/
def twoIsogenyKummerHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).toAffine.Point →+ Additive (Classes K) :=
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  dualTwoIsogenyKummerHom h2 hdisc hdisc'

/-- **Exactness of the `2`-isogeny Kummer sequence** over every field of characteristic `≠ 2`:
`ker(δ_φ) = range(φ)` (Silverman, GTM 106, Ch. X §4, Prop. 4.9). -/
theorem ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom {K : Type*} [Field K] [DecidableEq K]
    {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyKummerHom h2 hb hdisc).ker = (twoIsogenyHom h2 hb hdisc).range := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  ext Q
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hker
    change twoIsogenySelfKummerFun Q = 1 at hker
    rcases Q with _ | ⟨X, Y, hnsQ⟩
    · exact ⟨0, map_zero _⟩
    · have heqQ := (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hnsQ
      by_cases hX : X = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc hdisc' hnsQ hX] at hker ⊢
        simp only [twoIsogenyOrigin, twoIsogenySelfKummerFun, ↓reduceIte] at hker
        obtain ⟨w, hw⟩ := (classOf_eq_one_iff hdisc).mp hker
        have hw2 : w ^ 2 = a ^ 2 - 4 * b := by rw [sq, ← hw]
        let x : K := (-a + w) / 2
        have hx_quad : x ^ 2 + a * x + b = 0 := by
          dsimp [x]; field_simp [h2]; linear_combination hw2
        have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0] at hx_quad; simpa using hx_quad)
        have hnsP : (twoIsogenyCurve K a b).toAffine.Nonsingular x 0 :=
          (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x 0).mpr (by
            calc (0 : K) ^ 2 = x * 0 := by ring
              _ = x * (x ^ 2 + a * x + b) := by rw [hx_quad]
              _ = x ^ 3 + a * x ^ 2 + b * x := by ring)
        refine ⟨Point.some x 0 hnsP, ?_⟩
        change twoIsogenyFun h2 hb hdisc (Point.some x 0 hnsP) = twoIsogenyOrigin h2 hdisc hdisc'
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hnsP hx_ne]
        dsimp [twoIsogenyOrigin]
        simp only [Point.some.injEq, twoIsogenyX, twoIsogenyY, zero_mul, and_true]
        field_simp [hx_ne]
        linear_combination hx_quad
      · simp only [twoIsogenySelfKummerFun, hX, ↓reduceIte] at hker
        obtain ⟨u, hu⟩ := (classOf_eq_one_iff hX).mp hker
        have hu2 : u ^ 2 = X := by rw [sq, ← hu]
        have hu_ne : u ≠ 0 := fun hu0 ↦ hX (by rw [← hu2, hu0, zero_pow (by decide : 2 ≠ 0)])
        let x : K := (u ^ 2 - a + Y / u) / 2
        let y : K := u * x
        have hX_sub : Y ^ 2 = u ^ 2 * ((u ^ 2 - a) ^ 2 - 4 * b) := by
          calc Y ^ 2 = X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X := heqQ
            _ = u ^ 2 * ((u ^ 2 - a) ^ 2 - 4 * b) := by rw [← hu2]; ring
        have hx_prod : x * ((u ^ 2 - a - Y / u) / 2) = b := by
          dsimp [x]
          field_simp [h2, hu_ne]
          linear_combination -hX_sub
        have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0, zero_mul] at hx_prod; exact hx_prod.symm)
        have hbx : b / x = (u ^ 2 - a - Y / u) / 2 := by
          rw [div_eq_iff hx_ne]
          linear_combination -hx_prod
        have hX_recover : x + a + b / x = X := by
          rw [hbx, ← hu2]
          dsimp [x]
          field_simp [h2]; ring
        have hy_eq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
          have hu2' : u ^ 2 = x + a + b / x := hX_recover.symm ▸ hu2
          dsimp [y]
          calc (u * x) ^ 2 = u ^ 2 * x ^ 2 := by ring
            _ = (x + a + b / x) * x ^ 2 := by rw [hu2']
            _ = x ^ 3 + a * x ^ 2 + b * x := by field_simp [hx_ne]
        have hnsP : (twoIsogenyCurve K a b).toAffine.Nonsingular x y :=
          (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy_eq
        refine ⟨Point.some x y hnsP, ?_⟩
        change twoIsogenyFun h2 hb hdisc (Point.some x y hnsP) = Point.some X Y hnsQ
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hnsP hx_ne]
        simp only [Point.some.injEq, twoIsogenyX, twoIsogenyY]
        refine ⟨hX_recover, ?_⟩
        have h1 : y * (1 - b / x ^ 2) = u * (x - b / x) := by
          dsimp [y]; field_simp [hx_ne]
        rw [h1, hbx]
        dsimp [x]
        field_simp [h2, hu_ne]
        ring
  · rintro ⟨P, rfl⟩
    change twoIsogenySelfKummerFun (twoIsogenyFun h2 hb hdisc P) = 1
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · by_cases hx : x = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx, twoIsogenyFun_origin]
        rfl
      · have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
        by_cases hX0 : twoIsogenyX a b x = 0
        · simp only [twoIsogenySelfKummerFun, hX0, ↓reduceIte, classOf_eq_one_iff hdisc]
          refine ⟨2 * x + a, ?_⟩
          have hquad : x ^ 2 + a * x + b = 0 := by
            dsimp [twoIsogenyX] at hX0
            have hmul := congrArg (fun z ↦ x * z) hX0
            field_simp [hx] at hmul
            linear_combination hmul
          linear_combination -4 * hquad
        · simp only [twoIsogenySelfKummerFun, hX0, ↓reduceIte, classOf_eq_one_iff hX0]
          refine ⟨y / x, ?_⟩
          dsimp [twoIsogenyX]
          field_simp [hx]
          linear_combination -heq

private theorem twoIsogenyKummerHom_eq_dualTwoIsogenyKummerHom_halfChange
    {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (R : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point) :
    twoIsogenyKummerHom h2 hdisc (by
        have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
        rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb) R =
      dualTwoIsogenyKummerHom h2 hb hdisc
        ((variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b))
          (affineCurveEqPointEquiv
            (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm) R)) := by
  change Additive.ofMul (twoIsogenySelfKummerFun R) =
    Additive.ofMul (twoIsogenySelfKummerFun _)
  congr 1
  rcases R with _ | ⟨X', Y', hns'⟩
  · change twoIsogenySelfKummerFun (a := -2 * (-2 * a))
      (b := (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) 0 =
      twoIsogenySelfKummerFun
        (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
          (affineCurveEqPointEquiv _ 0))
    rw [map_zero, map_zero]; rfl
  · change twoIsogenySelfKummerFun (Point.some X' Y' hns') =
      twoIsogenySelfKummerFun
        (Point.some (variableChangeX (twoIsogenyHalfChange h2) X')
          (variableChangeY (twoIsogenyHalfChange h2) X' Y') _)
    have hX_eq : variableChangeX (twoIsogenyHalfChange h2) X' = (2 : K)⁻¹ ^ 2 * X' := by
      simp [variableChangeX, twoIsogenyHalfChange]
    by_cases hX' : X' = 0
    · subst hX'
      have hXs0 : variableChangeX (twoIsogenyHalfChange h2) 0 = 0 := by
        rw [hX_eq, mul_zero]
      simp only [twoIsogenySelfKummerFun, hXs0, ↓reduceIte]
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = (2 : K) ^ 2 := by norm_num
        rw [this]; exact pow_ne_zero 2 h2
      have h16b : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (4 * 4) * b := by ring
      rw [h16b, classOf_mul (mul_ne_zero h4 h4) hb, classOf_square, one_mul (M := Classes K)]
    · have hXs_ne : variableChangeX (twoIsogenyHalfChange h2) X' ≠ 0 := by
        rw [hX_eq]
        exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2)) hX'
      simp only [twoIsogenySelfKummerFun, hX', hXs_ne, ↓reduceIte]
      rw [hX_eq, sq, classOf_mul (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h2)) hX',
        classOf_square, one_mul (M := Classes K)]

/-- **Exactness of the dual `2`-isogeny Kummer sequence** over every field of characteristic `≠ 2`:
`ker(δ_{φ̂}) = range(φ̂)` (Silverman, GTM 106, Ch. X §4, Prop. 4.9). -/
theorem ker_dualTwoIsogenyKummerHom_eq_range_dualTwoIsogenyHom {K : Type*} [Field K]
    [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (dualTwoIsogenyKummerHom h2 hb hdisc).ker = (dualTwoIsogenyHom h2 hb hdisc).range := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  let e : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point ≃+
      (twoIsogenyCurve K a b).toAffine.Point :=
    (affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm)).trans
      (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b))
  have hdual_eq : ∀ Q, dualTwoIsogenyHom h2 hb hdisc Q = e (twoIsogenyHom h2 hdisc hdisc' Q) :=
    fun _ ↦ rfl
  ext P
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  have he_symm : e (e.symm P) = P := e.apply_symm_apply P
  calc dualTwoIsogenyKummerHom h2 hb hdisc P = 0
      ↔ twoIsogenyKummerHom h2 hdisc hdisc' (e.symm P) = 0 := by
          rw [twoIsogenyKummerHom_eq_dualTwoIsogenyKummerHom_halfChange h2 hb hdisc (e.symm P)]
          change dualTwoIsogenyKummerHom h2 hb hdisc P = 0 ↔
            dualTwoIsogenyKummerHom h2 hb hdisc (e (e.symm P)) = 0
          rw [he_symm]
    _ ↔ e.symm P ∈ (twoIsogenyKummerHom h2 hdisc hdisc').ker := Iff.rfl
    _ ↔ e.symm P ∈ (twoIsogenyHom h2 hdisc hdisc').range := by
          rw [ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom h2 hdisc hdisc']
    _ ↔ ∃ Q, dualTwoIsogenyHom h2 hb hdisc Q = P := by
          simp only [AddMonoidHom.mem_range, hdual_eq]
          constructor
          · rintro ⟨Q, hQ⟩; exact ⟨Q, by rw [hQ, he_symm]⟩
          · rintro ⟨Q, hQ⟩; exact ⟨Q, by rw [← hQ, e.symm_apply_apply]⟩

end KummerDescent

/-! ## Section 4: Finite-field point-count equality and Kummer surjectivity -/

section FiniteFieldTwoIsogeny

open SingleFold.Descent (Classes)

private theorem ringChar_ne_two_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ringChar F ≠ 2 := by
  intro h
  apply h2
  have h0 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [h])
  simpa using h0

private theorem card_sqrts_int {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (z : F) :
    (Fintype.card {u : F // u ^ 2 = z} : ℤ) = quadraticChar F z + 1 := by
  classical
  have hcard : Fintype.card {u : F // u ^ 2 = z} = ({u : F | u ^ 2 = z}.toFinset).card := by
    rw [Fintype.card_of_subtype {u : F | u ^ 2 = z}.toFinset (fun u ↦ by simp)]
  rw [hcard]
  exact quadraticChar_card_sqrts hF z

private theorem card_twoIsogenyCurve_point_eq_sum {F : Type*} [Field F] [Fintype F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (Nat.card (twoIsogenyCurve F a b).toAffine.Point : ℤ) =
      1 + (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_two_ne_zero h2
  let E := (twoIsogenyCurve F a b).toAffine
  let Carrier := Unit ⊕ (Σ x : F, {y : F // y ^ 2 = x ^ 3 + a * x ^ 2 + b * x})
  have hequiv : E.Point ≃ Carrier :=
    { toFun := fun P ↦ match P with
        | 0 => Sum.inl ()
        | Point.some x y hns =>
            Sum.inr ⟨x, y, (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns⟩
      invFun := fun c ↦ match c with
        | Sum.inl () => 0
        | Sum.inr ⟨x, y, hy⟩ =>
            Point.some x y ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy)
      left_inv := fun P ↦ by rcases P with _ | ⟨x, y, hns⟩ <;> rfl
      right_inv := fun c ↦ by rcases c with ⟨⟨⟩⟩ | ⟨x, y, hy⟩ <;> rfl }
  have hnat : Nat.card E.Point =
      1 + ∑ x : F, Fintype.card {y : F // y ^ 2 = x ^ 3 + a * x ^ 2 + b * x} := by
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_unique, Fintype.card_sigma]
  have hZ := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hZ
  rw [hZ]
  simp_rw [card_sqrts_int hF, Finset.sum_add_distrib]
  simp
  ring

/-- **Finite-field point-count equality across Vélu `2`-isogenies** (Silverman, GTM 106,
Ch. V Exercise 5.4): over every finite field `F` with `(2 : F) ≠ 0`, `b ≠ 0`, and
`a² - 4 b ≠ 0`, `#E'_{a, b}(F) = #E_{a, b}(F)`. -/
theorem card_twoIsogenyCodomain_point_eq {F : Type*} [Field F] [Finite F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (twoIsogenyCodomain F a b).toAffine.Point =
      Nat.card (twoIsogenyCurve F a b).toAffine.Point := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_two_ne_zero h2
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : F) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  have hc₁ := card_twoIsogenyCurve_point_eq_sum h2 hb hdisc
  have hc₂ := card_twoIsogenyCurve_point_eq_sum h2 hdisc hdisc'
  let f : {x : F // x ≠ 0} → F := fun x ↦ twoIsogenyX a b x.1
  let Q₂ : F → F := fun X ↦ X ^ 2 + (-2 * a) * X + (a ^ 2 - 4 * b)
  have hfiber_card : ∀ X : F,
      (Fintype.card {x : {x : F // x ≠ 0} // f x = X} : ℤ) = quadraticChar F (Q₂ X) + 1 := by
    intro X
    rw [← card_sqrts_int hF (Q₂ X)]
    congr 1
    refine Fintype.card_congr
      { toFun := fun ⟨⟨x, hx⟩, hfx⟩ ↦
          ⟨2 * x + (a - X), by
            have hquad : x ^ 2 + (a - X) * x + b = 0 := by
              dsimp [f, twoIsogenyX] at hfx
              have hm := congrArg (fun z ↦ x * z) (sub_eq_zero.mpr hfx)
              field_simp [hx] at hm
              linear_combination hm
            dsimp [Q₂]
            linear_combination 4 * hquad⟩
        invFun := fun ⟨w, hw⟩ ↦
          let x : F := (w - (a - X)) / 2
          have hquad : x ^ 2 + (a - X) * x + b = 0 := by
            dsimp [x]; field_simp [h2]; dsimp [Q₂] at hw; linear_combination hw
          have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0] at hquad; simpa using hquad)
          ⟨⟨x, hx_ne⟩, by
            dsimp [f, twoIsogenyX]
            rw [← sub_eq_zero]
            field_simp [hx_ne]
            linear_combination hquad⟩
        left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          dsimp
          field_simp [h2]; ring
        right_inv := fun ⟨w, _⟩ ↦ by
          apply Subtype.ext
          dsimp
          field_simp [h2]; ring }
  have hsum_eq : ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x) =
      ∑ X : F, quadraticChar F (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X) := by
    have hE₁_nz : ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x) =
        ∑ x : {x : F // x ≠ 0}, quadraticChar F (f x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      have h0 : quadraticChar F ((0 : F) ^ 3 + a * 0 ^ 2 + b * 0) = 0 := by
        simp
      rw [h0, zero_add]
      symm
      refine Finset.sum_bij (fun (x : {x : F // x ≠ 0}) _ ↦ x.1)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨x, hx⟩ _ ↦ ?_)
      have hfac : x ^ 3 + a * x ^ 2 + b * x = x ^ 2 * twoIsogenyX a b x := by
        dsimp [twoIsogenyX]; field_simp [hx]
      dsimp [f]
      rw [hfac, map_mul, quadraticChar_sq_one' hx, one_mul]
    have hfiber : ∑ x : {x : F // x ≠ 0}, quadraticChar F (f x) =
        ∑ X : F, (quadraticChar F (Q₂ X) + 1) * quadraticChar F X := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      have hconst : ∑ x ∈ Finset.univ.filter (fun x : {x : F // x ≠ 0} ↦ f x = X),
          quadraticChar F (f x) =
          ∑ x ∈ Finset.univ.filter (fun x : {x : F // x ≠ 0} ↦ f x = X),
            quadraticChar F X :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [← hfiber_card X, Fintype.card_of_subtype (Finset.univ.filter fun x ↦ f x = X)
        (fun x ↦ by simp)]
    rw [hE₁_nz, hfiber]
    have hexpand : ∀ X : F, (quadraticChar F (Q₂ X) + 1) * quadraticChar F X =
        quadraticChar F (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X) + quadraticChar F X := by
      intro X
      have hfac : X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X = Q₂ X * X := by
        dsimp [Q₂]; ring
      rw [add_mul, one_mul, hfac, map_mul]
    simp_rw [hexpand, Finset.sum_add_distrib]
    rw [quadraticChar_sum_zero hF, add_zero]
  have hZ_eq : (Nat.card (twoIsogenyCodomain F a b).toAffine.Point : ℤ) =
      (Nat.card (twoIsogenyCurve F a b).toAffine.Point : ℤ) := by
    rw [hc₁, hc₂, hsum_eq]
  exact Int.ofNat.inj hZ_eq

private theorem natCard_classes_of_finite {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) : Nat.card (Classes F) = 2 := by
  classical
  let _ := Fintype.ofFinite Fˣ
  let sqHom : Fˣ →* Fˣ := powMonoidHom (α := Fˣ) 2
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hne : (1 : Fˣ) ≠ (-1 : Fˣ) := by
      intro h
      have hv : (1 : F) = -1 := congrArg Units.val h
      exact h2 (by linear_combination hv)
    have hker_set : (sqHom.ker : Set Fˣ) = ({1, -1} : Finset Fˣ) := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, sqHom, powMonoidHom_apply]
      constructor
      · intro hu
        have hval : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      · rintro (rfl | rfl) <;> ext <;> simp
    have hcard_eq : Nat.card sqHom.ker = Nat.card (({1, -1} : Finset Fˣ) : Set Fˣ) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hker_set x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  have h1 := Subgroup.card_mul_index sqHom.range
  unfold Subgroup.index at h1
  have h2_iso : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card Fˣ := by
    have heq := Subgroup.card_mul_index sqHom.ker
    unfold Subgroup.index at heq
    have hq : Nat.card (Fˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [hker_card] at h2_iso
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2_iso.symm)

/-- Over every finite field `F` with `(2 : F) ≠ 0`, `b ≠ 0`, and `a² - 4 b ≠ 0`, the `2`-isogeny
Kummer connecting homomorphism `twoIsogenyKummerHom h2 hb hdisc` is surjective onto
`Additive (SingleFold.Descent.Classes F)`. -/
theorem twoIsogenyKummerHom_surjective_of_finite {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (twoIsogenyKummerHom h2 hb hdisc) := by
  classical
  open LocalReduction in
  let _ : Finite (twoIsogenyCurve F a b).toAffine.Point := inferInstance
  open LocalReduction in
  let _ : Finite (twoIsogenyCodomain F a b).toAffine.Point := inferInstance
  let φ := twoIsogenyHom h2 hb hdisc
  let δ := twoIsogenyKummerHom h2 hb hdisc
  have hker_φ : Nat.card φ.ker = 2 := by
    have hne : (0 : (twoIsogenyCurve F a b).toAffine.Point) ≠ twoIsogenyOrigin h2 hb hdisc := by
      dsimp [twoIsogenyOrigin]; exact fun h ↦ nomatch h
    let S : Finset (twoIsogenyCurve F a b).toAffine.Point := {0, twoIsogenyOrigin h2 hb hdisc}
    have hset : (φ.ker : Set (twoIsogenyCurve F a b).toAffine.Point) =
        (↑S : Set (twoIsogenyCurve F a b).toAffine.Point) := by
      ext P
      simp [S, φ, mem_ker_twoIsogenyHom_iff h2 hb hdisc]
    have hcard_eq : Nat.card φ.ker =
        Nat.card (↑S : Set (twoIsogenyCurve F a b).toAffine.Point) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hset x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  have hφ_iso : Nat.card φ.range * Nat.card φ.ker =
      Nat.card (twoIsogenyCurve F a b).toAffine.Point := by
    have heq := AddSubgroup.card_mul_index φ.ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (_ ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  have hδ_iso : Nat.card δ.range * Nat.card δ.ker =
      Nat.card (twoIsogenyCodomain F a b).toAffine.Point := by
    have heq := AddSubgroup.card_mul_index δ.ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (_ ⧸ δ.ker) = Nat.card δ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom h2 hb hdisc,
    card_twoIsogenyCodomain_point_eq h2 hb hdisc, ← hφ_iso, hker_φ] at hδ_iso
  have hrange_card : Nat.card δ.range = 2 := by
    have hpos : 0 < Nat.card φ.range := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    linarith
  have hcod_card : Nat.card (Additive (Classes F)) = 2 := by
    rw [Nat.card_congr Additive.toMul]
    exact natCard_classes_of_finite h2
  have htop : δ.range = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (hrange_card.trans hcod_card.symm)
  intro c
  have hmem : c ∈ δ.range := by rw [htop]; trivial
  exact hmem

/-- Over every finite field `F` with `(2 : F) ≠ 0`, `b ≠ 0`, and `a² - 4 b ≠ 0`, the dual
`2`-isogeny Kummer connecting homomorphism `dualTwoIsogenyKummerHom h2 hb hdisc` is surjective
onto `Additive (SingleFold.Descent.Classes F)`. -/
theorem dualTwoIsogenyKummerHom_surjective_of_finite {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (dualTwoIsogenyKummerHom h2 hb hdisc) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : F) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  intro c
  obtain ⟨R, hR⟩ := twoIsogenyKummerHom_surjective_of_finite h2 hdisc hdisc' c
  refine ⟨(variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve F a b))
    (affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul h2).symm) R), ?_⟩
  rw [← twoIsogenyKummerHom_eq_dualTwoIsogenyKummerHom_halfChange h2 hb hdisc R, hR]

end FiniteFieldTwoIsogeny

/-! ## Section 5: Local Hasse–Weil Euler polynomial invariance at good odd primes -/

section DVRTwoIsogenyLocalEulerFactor

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem localPolynomial_of_integral_residue_delta_ne_zero
    (I : WeierstrassCurve R)
    (hΔ_res : IsLocalRing.residue R I.Δ ≠ 0) :
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - Nat.card (I.map (IsLocalRing.residue R)).toAffine.Point
    (I.baseChange K).localPolynomial R = 1 - C a * X + C q * X ^ 2 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  have hIntW : WeierstrassCurve.IsIntegral R W := ⟨⟨I, rfl⟩⟩
  have hΔ_not_mem : I.Δ ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal := by
    change I.Δ ∉ IsLocalRing.maximalIdeal R
    intro hmem
    exact hΔ_res (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hv_WΔ : v W.Δ = 1 := by
    have hmapΔ : W.Δ = algebraMap R K I.Δ := WeierstrassCurve.map_Δ I (algebraMap R K)
    rw [hmapΔ]
    have hle : v (algebraMap R K I.Δ) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ I.Δ
    have hnot_lt : ¬ v (algebraMap R K I.Δ) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hΔ_not_mem
    exact le_antisymm hle (not_lt.mp hnot_lt)
  have hΔ_ne : W.Δ ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hv_WΔ]; exact one_ne_zero)
  have hMinW : WeierstrassCurve.IsMinimal R W := by
    refine ⟨⟨by dsimp only; rwa [one_smul], fun C hIntC _ ↦ ?_⟩⟩
    have hv_le : v (C • W).Δ ≤ 1 := by
      obtain ⟨d, hd⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R (C • W)
      rw [← hd]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ d
    change (valuation_Δ_aux R (C • W)).1 ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).1
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • W),
      valuation_Δ_aux_eq_of_isIntegral R W, hv_WΔ]
    exact hv_le
  have hgood : W.HasGoodReduction R :=
    (WeierstrassCurve.hasGoodReduction_iff (R := R) (W := W)).mpr ⟨hMinW, hv_WΔ⟩
  have hIM : W.integralModel R = I := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact WeierstrassCurve.baseChange_integralModel_eq R W
  have hred : W.reduction R = I.map (IsLocalRing.residue R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM]
  rw [RationalEuler.dvr_localPolynomial_eq_of_isMinimal R W hΔ_ne]
  simp only [hgood, ↓reduceIte, hred]

/-- **Local Hasse–Weil Euler polynomial invariance across Vélu `2`-isogenies at good odd primes**:
over any discrete valuation ring `R` with finite residue field `F = ResidueField R` of
characteristic `≠ 2`, if `a₀, b₀ ∈ R` satisfy `b̄₀ ≠ 0` and `ā₀² - 4 b̄₀ ≠ 0` in `F`, then
`twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)` and
`twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)` have identical Mathlib minimal local
Hasse–Weil polynomials over `R`. -/
theorem localPolynomial_twoIsogeny_eq_of_good_odd {a₀ b₀ : R}
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (hb : IsLocalRing.residue R b₀ ≠ 0)
    (hdisc : (IsLocalRing.residue R a₀) ^ 2 - 4 * IsLocalRing.residue R b₀ ≠ 0) :
    (twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R =
      (twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R := by
  let I₁ : WeierstrassCurve R := twoIsogenyCurve R a₀ b₀
  let I₂ : WeierstrassCurve R := twoIsogenyCodomain R a₀ b₀
  have h16 : (16 : IsLocalRing.ResidueField R) ≠ 0 := by
    have : (16 : IsLocalRing.ResidueField R) = (2 : IsLocalRing.ResidueField R) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ₁_res : IsLocalRing.residue R I₁.Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    simp only [map_mul, map_pow, map_sub, map_ofNat]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hdisc
  have hΔ₂_res : IsLocalRing.residue R I₂.Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat]
    have hid : (-2 * IsLocalRing.residue R a₀) ^ 2 -
        4 * ((IsLocalRing.residue R a₀) ^ 2 - 4 * IsLocalRing.residue R b₀) =
        16 * IsLocalRing.residue R b₀ := by ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hdisc)) (mul_ne_zero h16 hb)
  have hW₁ : I₁.baseChange K = twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₁, WeierstrassCurve.baseChange, twoIsogenyCurve]
  have hW₂ : I₂.baseChange K = twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₂, WeierstrassCurve.baseChange, twoIsogenyCurve, map_ofNat]
  have hred₁ : I₁.map (IsLocalRing.residue R) =
      twoIsogenyCurve (IsLocalRing.ResidueField R)
        (IsLocalRing.residue R a₀) (IsLocalRing.residue R b₀) := by
    ext <;> simp [I₁, twoIsogenyCurve]
  have hred₂ : I₂.map (IsLocalRing.residue R) =
      twoIsogenyCodomain (IsLocalRing.ResidueField R)
        (IsLocalRing.residue R a₀) (IsLocalRing.residue R b₀) := by
    ext <;> simp [I₂, twoIsogenyCurve, map_ofNat]
  rw [← hW₁, ← hW₂,
    localPolynomial_of_integral_residue_delta_ne_zero R I₁ hΔ₁_res,
    localPolynomial_of_integral_residue_delta_ne_zero R I₂ hΔ₂_res]
  simp only [hred₁, hred₂, card_twoIsogenyCodomain_point_eq h2 hb hdisc]

end DVRTwoIsogenyLocalEulerFactor

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
