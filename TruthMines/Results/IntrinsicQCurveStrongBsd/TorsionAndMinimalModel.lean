module

public import TruthMines.Results.IntrinsicQCurveStrongBsd.Arithmetic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.PrimeToPDivisibility
public import TruthMines.Core.NumberTheory.Arith.Place.Residue

/-!
# Universal Global Minimal Models, Dyadic Smooth Reduction `#W̃(𝔽₂) = 3`, `ZMod 31` `3`-Division Irreducibility, and Exact Torsion Cardinalities for `(W_{56}^{(d_q)}, σ(W_{56}^{(d_q)}))`

Proves in Lean 4 (standard kernel axioms only):
1. **Universal Global Minimal Models (`C_{min} = ⟨2, 2, ±√2, 4⟩` for all `d = 1 + 4 k`, `k ∈ ℤ`)**:
   `level56MinimalChange • level56QCurveTwist (1 + 4 * k) = level56MinimalTwist k` and
   `level56MinimalConjChange • level56QCurveConjTwist (1 + 4 * k) = level56MinimalConjTwist k`, with
   `(level56MinimalTwist k).Δ = (1 + 4 * k)⁶ * (-7 + 14√2)` and
   `(level56MinimalConjTwist k).Δ = (1 + 4 * k)⁶ * (-7 - 14√2)` (units at the dyadic place `(√2)`);
2. **Absence of `4`-Torsion Across All Nonzero Twists (`d ≠ 0`)**:
   via `(3 x² + 2 a x + b)² - 4 (x³ + a x² + b x)(2 x + a) = (x² - b)²` and
   `not_isSquare_one_sub_two_sqrtTwo` / `not_isSquare_one_add_two_sqrtTwo`;
3. **Exact `3`-Division Polynomial Factorization and Absence of `3`-Torsion Across All Odd-Prime
   Signed Twists `d_q = signedPrimeDisc q` (Including `q = 3`)**:
   `3 t⁴ ± 16√2 t³ + 6(4 ∓ 8√2) t² - (4 ∓ 8√2)² = (t - 2)(3 t³ + (6 ± 16√2) t² + (36 ∓ 16√2) t + (72 ∓ 32√2))`,
   homogenized `ZMod 31` cubic irreducibility (`√2 ↦ ±8 mod 31`), and non-squareness of `±q` in
   `ℚ(√2)` for every odd prime `q`;
4. **Dyadic `(√2)` Good Reduction (`#W̃(𝔽₂) = 3`) and Exact Torsion Orders**:
   `Nat.card (AddCommGroup.torsion level56QCurve.toAffine.Point) = 6`,
   `Nat.card (AddCommGroup.torsion level56QCurveConj.toAffine.Point) = 6`, and for every
   `q ∈ admissibleLevel56Primes` (including `q = 3`),
   `Nat.card (AddCommGroup.torsion (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) = 2` and
   `Nat.card (AddCommGroup.torsion (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) = 2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.IntrinsicQCurveStrongBsd

open WeierstrassCurve IntermediateField NumberField IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical Padic

/-! ## Section 1: Universal Global Minimal Models for `d = 1 + 4 k` (`k ∈ ℤ`) -/

/-- Universal minimalizing coordinate change `C_{min} = ⟨2, 2, √2, 4⟩` (`x = 4 X + 2`,
`y = 8 Y + 4√2 X + 4`) for `W_{56}^{(1 + 4 k)}` over `K = ℚ(√2)`. -/
def level56MinimalChange : VariableChange realQuadTwoField :=
  ⟨Units.mk0 2 (two_ne_zero : (2 : realQuadTwoField) ≠ 0), 2, sqrtTwo, 4⟩

/-- Conjugate universal minimalizing coordinate change `C'_{min} = ⟨2, 2, -√2, 4⟩` for
`σ(W_{56}^{(1 + 4 k)})` over `K = ℚ(√2)`. -/
def level56MinimalConjChange : VariableChange realQuadTwoField :=
  ⟨Units.mk0 2 (two_ne_zero : (2 : realQuadTwoField) ≠ 0), 2, -sqrtTwo, 4⟩

/-- Universal global minimal model `W_{56, min}^{(1 + 4 k)}` over `ℤ[√2]`:
`Y² + √2 X Y + Y = X³ + (1 + (1 + 4k)√2) X² + (1 + 2k + (4 - 8√2)k²) X + ((1 - √2)k + (2 - 4√2)k²)`. -/
def level56MinimalTwist (k : ℤ) : WeierstrassCurve realQuadTwoField :=
  { a₁ := sqrtTwo
    a₂ := 1 + ((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo
    a₃ := 1
    a₄ := 1 + 2 * (k : realQuadTwoField) + (4 - 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    a₆ := (1 - sqrtTwo) * (k : realQuadTwoField) +
      (2 - 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2 }

/-- Conjugate universal global minimal model `σ(W_{56, min}^{(1 + 4 k)})` over `ℤ[√2]`. -/
def level56MinimalConjTwist (k : ℤ) : WeierstrassCurve realQuadTwoField :=
  { a₁ := -sqrtTwo
    a₂ := 1 - ((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo
    a₃ := 1
    a₄ := 1 + 2 * (k : realQuadTwoField) + (4 + 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    a₆ := (1 + sqrtTwo) * (k : realQuadTwoField) +
      (2 + 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2 }

theorem level56MinimalChange_twist (k : ℤ) :
    level56MinimalChange • level56QCurveTwist (1 + 4 * k) = level56MinimalTwist k := by
  have hu : (↑level56MinimalChange.u⁻¹ : realQuadTwoField) = (2⁻¹ : realQuadTwoField) := by
    simp [level56MinimalChange, Units.val_inv_eq_inv_val]
  have hr : level56MinimalChange.r = 2 := rfl
  have hs : level56MinimalChange.s = sqrtTwo := rfl
  have ht : level56MinimalChange.t = 4 := rfl
  have ha1 : (level56QCurveTwist (1 + 4 * k)).a₁ = 0 := rfl
  have ha2 : (level56QCurveTwist (1 + 4 * k)).a₂ =
      ((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo) := rfl
  have ha3 : (level56QCurveTwist (1 + 4 * k)).a₃ = 0 := rfl
  have ha4 : (level56QCurveTwist (1 + 4 * k)).a₄ =
      ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) := rfl
  have ha6 : (level56QCurveTwist (1 + 4 * k)).a₆ = 0 := rfl
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · rw [WeierstrassCurve.variableChange_a₁, hu, ha1, hs]
    change (2⁻¹ : realQuadTwoField) * (0 + 2 * sqrtTwo) = sqrtTwo
    ring
  · rw [WeierstrassCurve.variableChange_a₂, hu, ha1, ha2, hr, hs, sqrtTwo_sq]
    change (2⁻¹ : realQuadTwoField) ^ 2 *
        (((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo) - sqrtTwo * 0 + 3 * 2 - 2) =
      1 + ((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo
    ring
  · rw [WeierstrassCurve.variableChange_a₃, hu, ha1, ha3, hr, ht]
    change (2⁻¹ : realQuadTwoField) ^ 3 * (0 + 2 * 0 + 2 * 4) = 1
    norm_num
  · rw [WeierstrassCurve.variableChange_a₄, hu, ha1, ha2, ha3, ha4, hr, hs, ht]
    change (2⁻¹ : realQuadTwoField) ^ 4 *
        (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) - sqrtTwo * 0 +
          2 * 2 * (((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo)) -
          (4 + 2 * sqrtTwo) * 0 + 3 * 2 ^ 2 - 2 * sqrtTwo * 4) =
      1 + 2 * (k : realQuadTwoField) + (4 - 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    push_cast; ring
  · rw [WeierstrassCurve.variableChange_a₆, hu, ha1, ha2, ha3, ha4, ha6, hr, ht]
    change (2⁻¹ : realQuadTwoField) ^ 6 *
        (0 + 2 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) +
          2 ^ 2 * (((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo)) +
          2 ^ 3 - 4 * 0 - 4 ^ 2 - 2 * 4 * 0) =
      (1 - sqrtTwo) * (k : realQuadTwoField) + (2 - 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    push_cast; ring

theorem level56MinimalConjChange_twist (k : ℤ) :
    level56MinimalConjChange • level56QCurveConjTwist (1 + 4 * k) = level56MinimalConjTwist k := by
  have hu : (↑level56MinimalConjChange.u⁻¹ : realQuadTwoField) = (2⁻¹ : realQuadTwoField) := by
    simp [level56MinimalConjChange, Units.val_inv_eq_inv_val]
  have hr : level56MinimalConjChange.r = 2 := rfl
  have hs : level56MinimalConjChange.s = -sqrtTwo := rfl
  have ht : level56MinimalConjChange.t = 4 := rfl
  have ha1 : (level56QCurveConjTwist (1 + 4 * k)).a₁ = 0 := rfl
  have ha2 : (level56QCurveConjTwist (1 + 4 * k)).a₂ =
      -(((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo)) := rfl
  have ha3 : (level56QCurveConjTwist (1 + 4 * k)).a₃ = 0 := rfl
  have ha4 : (level56QCurveConjTwist (1 + 4 * k)).a₄ =
      ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) := rfl
  have ha6 : (level56QCurveConjTwist (1 + 4 * k)).a₆ = 0 := rfl
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · rw [WeierstrassCurve.variableChange_a₁, hu, ha1, hs]
    change (2⁻¹ : realQuadTwoField) * (0 + 2 * (-sqrtTwo)) = -sqrtTwo
    ring
  · rw [WeierstrassCurve.variableChange_a₂, hu, ha1, ha2, hr, hs, neg_sq, sqrtTwo_sq]
    change (2⁻¹ : realQuadTwoField) ^ 2 *
        (-(((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo)) - (-sqrtTwo) * 0 + 3 * 2 - 2) =
      1 - ((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo
    ring
  · rw [WeierstrassCurve.variableChange_a₃, hu, ha1, ha3, hr, ht]
    change (2⁻¹ : realQuadTwoField) ^ 3 * (0 + 2 * 0 + 2 * 4) = 1
    norm_num
  · rw [WeierstrassCurve.variableChange_a₄, hu, ha1, ha2, ha3, ha4, hr, hs, ht]
    change (2⁻¹ : realQuadTwoField) ^ 4 *
        (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) - (-sqrtTwo) * 0 +
          2 * 2 * (-(((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo))) -
          (4 + 2 * (-sqrtTwo)) * 0 + 3 * 2 ^ 2 - 2 * (-sqrtTwo) * 4) =
      1 + 2 * (k : realQuadTwoField) + (4 + 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    push_cast; ring
  · rw [WeierstrassCurve.variableChange_a₆, hu, ha1, ha2, ha3, ha4, ha6, hr, ht]
    change (2⁻¹ : realQuadTwoField) ^ 6 *
        (0 + 2 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) +
          2 ^ 2 * (-(((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo))) +
          2 ^ 3 - 4 * 0 - 4 ^ 2 - 2 * 4 * 0) =
      (1 + sqrtTwo) * (k : realQuadTwoField) + (2 + 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2
    push_cast; ring

theorem level56MinimalTwist_Δ (k : ℤ) :
    (level56MinimalTwist k).Δ =
      ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 * (-7 + 14 * sqrtTwo) := by
  rw [← level56MinimalChange_twist k, WeierstrassCurve.variableChange_Δ]
  have hu : (↑level56MinimalChange.u⁻¹ : realQuadTwoField) = (2⁻¹ : realQuadTwoField) := by
    simp [level56MinimalChange, Units.val_inv_eq_inv_val]
  rw [hu]
  dsimp [level56QCurveTwist]
  rw [twoIsogenyCurve_delta]
  have hsq2 : sqrtTwo ^ 2 = 2 := sqrtTwo_sq
  have h1 : (4 - 8 * sqrtTwo : realQuadTwoField) ^ 2 *
      ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) =
      256 * (-7 + 14 * sqrtTwo) := by
    calc (4 - 8 * sqrtTwo : realQuadTwoField) ^ 2 *
          ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo))
        = (16 - 64 * sqrtTwo + 64 * sqrtTwo ^ 2) *
            (16 * sqrtTwo ^ 2 - 16 + 32 * sqrtTwo) := by ring
      _ = (144 - 64 * sqrtTwo) * (16 + 32 * sqrtTwo) := by rw [hsq2]; ring
      _ = 2304 + 3584 * sqrtTwo - 2048 * sqrtTwo ^ 2 := by ring
      _ = 256 * (-7 + 14 * sqrtTwo) := by rw [hsq2]; ring
  calc (2⁻¹ : realQuadTwoField) ^ 12 *
        (16 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ^ 2 *
          ((((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
            4 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))))
      = (2⁻¹ : realQuadTwoField) ^ 12 * 16 *
          ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 *
          ((4 - 8 * sqrtTwo) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo))) := by ring
    _ = ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 * (-7 + 14 * sqrtTwo) := by
        rw [h1]; ring

theorem level56MinimalConjTwist_Δ (k : ℤ) :
    (level56MinimalConjTwist k).Δ =
      ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 * (-7 - 14 * sqrtTwo) := by
  rw [← level56MinimalConjChange_twist k, WeierstrassCurve.variableChange_Δ]
  have hu : (↑level56MinimalConjChange.u⁻¹ : realQuadTwoField) = (2⁻¹ : realQuadTwoField) := by
    simp [level56MinimalConjChange, Units.val_inv_eq_inv_val]
  rw [hu]
  dsimp [level56QCurveConjTwist]
  rw [twoIsogenyCurve_delta]
  have hsq2 : sqrtTwo ^ 2 = 2 := sqrtTwo_sq
  have h1 : (4 + 8 * sqrtTwo : realQuadTwoField) ^ 2 *
      ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) =
      256 * (-7 - 14 * sqrtTwo) := by
    calc (4 + 8 * sqrtTwo : realQuadTwoField) ^ 2 *
          ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo))
        = (16 + 64 * sqrtTwo + 64 * sqrtTwo ^ 2) *
            (16 * sqrtTwo ^ 2 - 16 - 32 * sqrtTwo) := by ring
      _ = (144 + 64 * sqrtTwo) * (16 - 32 * sqrtTwo) := by rw [hsq2]; ring
      _ = 2304 - 3584 * sqrtTwo - 2048 * sqrtTwo ^ 2 := by ring
      _ = 256 * (-7 - 14 * sqrtTwo) := by rw [hsq2]; ring
  calc (2⁻¹ : realQuadTwoField) ^ 12 *
        (16 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) ^ 2 *
          ((-(((1 + 4 * k : ℤ) : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
            4 * (((1 + 4 * k : ℤ) : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))))
      = (2⁻¹ : realQuadTwoField) ^ 12 * 16 *
          ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 *
          ((4 + 8 * sqrtTwo) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo))) := by ring
    _ = ((1 + 4 * k : ℤ) : realQuadTwoField) ^ 6 * (-7 - 14 * sqrtTwo) := by
        rw [h1]; ring

theorem isElliptic_level56MinimalTwist (k : ℤ) : (level56MinimalTwist k).IsElliptic := by
  rw [← level56MinimalChange_twist k]
  have hk : (1 + 4 * k : ℤ) ≠ 0 := by omega
  let _ : (level56QCurveTwist (1 + 4 * k)).IsElliptic := isElliptic_level56QCurveTwist hk
  infer_instance

theorem isElliptic_level56MinimalConjTwist (k : ℤ) : (level56MinimalConjTwist k).IsElliptic := by
  rw [← level56MinimalConjChange_twist k]
  have hk : (1 + 4 * k : ℤ) ≠ 0 := by omega
  let _ : (level56QCurveConjTwist (1 + 4 * k)).IsElliptic := isElliptic_level56QCurveConjTwist hk
  infer_instance

theorem signedPrimeDisc_eq_one_add_four_mul {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ k : ℤ, signedPrimeDisc q = 1 + 4 * k := by
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  unfold signedPrimeDisc
  split_ifs with h4
  · exact ⟨((q / 4 : ℕ) : ℤ), by omega⟩
  · have h43 : q % 4 = 3 := by omega
    exact ⟨-(((q + 1) / 4 : ℕ) : ℤ), by omega⟩

/-! ## Section 2: Absence of `4`-Torsion Across All Twists (`d ≠ 0`) -/

theorem not_exists_two_nsmul_eq_origin_of_not_isSquare {F : Type*} [Field F] [DecidableEq F]
    (hchar : (2 : F) ≠ 0) {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hnotsq : ¬ IsSquare b) :
    ¬ ∃ P : (twoIsogenyCurve F a b).toAffine.Point,
      (2 : ℕ) • P = twoIsogenyOrigin hchar hb hdisc := by
  let E := twoIsogenyCurve F a b
  rintro ⟨P, hP⟩
  cases P with
  | zero =>
    change (2 : ℕ) • (0 : E.toAffine.Point) = twoIsogenyOrigin hchar hb hdisc at hP
    rw [nsmul_zero] at hP
    dsimp [twoIsogenyOrigin] at hP
    nomatch hP
  | some x y hns =>
    rw [two_nsmul] at hP
    by_cases hy : y = E.toAffine.negY x y
    · rw [Affine.Point.add_of_Y_eq rfl hy] at hP
      dsimp [twoIsogenyOrigin] at hP
      nomatch hP
    · rw [Affine.Point.add_self_of_Y_ne hy] at hP
      dsimp [twoIsogenyOrigin] at hP
      injection hP with hx0 _
      have hy_ne : y ≠ 0 := by
        intro hy0
        apply hy
        dsimp [E, twoIsogenyCurve, WeierstrassCurve.toAffine, Affine.negY]
        rw [hy0]; ring
      have h2y_ne : 2 * y ≠ 0 := mul_ne_zero hchar hy_ne
      have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x :=
        (twoIsogenyCurve_nonsingular_iff hchar hb hdisc x y).mp hns
      have hslope : E.toAffine.slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
        rw [Affine.slope_of_Y_ne rfl hy]
        dsimp [E, twoIsogenyCurve, WeierstrassCurve.toAffine, Affine.negY]
        congr 1 <;> ring
      have hx0' : (E.toAffine.slope x x y y) ^ 2 - a - x - x = 0 := by
        have ha1 : E.toAffine.a₁ = 0 := rfl
        have ha2 : E.toAffine.a₂ = a := rfl
        rw [ha1, ha2, zero_mul, add_zero] at hx0
        exact hx0
      rw [hslope] at hx0'
      have hmul : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 * (2 * y) ^ 2 -
          (a + 2 * x) * (2 * y) ^ 2 = 0 := by
        linear_combination (2 * y) ^ 2 * hx0'
      have hdiv_sq : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 * (2 * y) ^ 2 =
          (3 * x ^ 2 + 2 * a * x + b) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y_ne)]
      rw [hdiv_sq, show (2 * y) ^ 2 = 4 * y ^ 2 by ring, heq] at hmul
      have hsq : (x ^ 2 - b) ^ 2 = 0 := by linear_combination hmul
      have hxb : b = x * x := by
        have h0 : x ^ 2 - b = 0 := sq_eq_zero_iff.mp hsq
        linear_combination -h0
      exact hnotsq ⟨x, hxb⟩

theorem not_four_dvd_card_torsion_of_twoIsogenyCurve {F : Type*} [Field F] [CharZero F]
    [DecidableEq F] {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hnotsq_disc : ¬ IsSquare (a ^ 2 - 4 * b)) (hnotsq_b : ¬ IsSquare b)
    [Finite (AddCommGroup.torsion (twoIsogenyCurve F a b).toAffine.Point)] :
    ¬ (4 ∣ Nat.card (AddCommGroup.torsion (twoIsogenyCurve F a b).toAffine.Point)) := by
  let E := twoIsogenyCurve F a b
  have hchar : (2 : F) ≠ 0 := two_ne_zero
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic hchar hb hdisc
  let T := AddCommGroup.torsion E.toAffine.Point
  let P₂ := AddCommGroup.primaryComponent T 2
  let _ : Fintype P₂ := Fintype.ofFinite P₂
  intro h4_dvd
  have hmul : Nat.card P₂ * P₂.index = Nat.card T := AddSubgroup.card_mul_index P₂
  have hodd_idx : ¬ (2 ∣ P₂.index) := by
    intro hdvd
    let _ : Fintype (T ⧸ P₂) := Fintype.ofFinite (T ⧸ P₂)
    have hdvd' : 2 ∣ Fintype.card (T ⧸ P₂) := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd'
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective P₂ q
    have h2q : (2 : ℕ) • QuotientAddGroup.mk' P₂ t = 0 := by
      rw [← hq, addOrderOf_nsmul_eq_zero]
    rw [← map_nsmul] at h2q
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp ((QuotientAddGroup.eq_zero_iff _).mp h2q)
    have htP : t ∈ P₂ := AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by
      rw [pow_succ, mul_comm, mul_nsmul, hk]⟩
    have hq0 : QuotientAddGroup.mk' P₂ t = 0 := (QuotientAddGroup.eq_zero_iff t).mpr htP
    rw [hq0, addOrderOf_zero] at hq
    omega
  have h4_P₂ : 4 ∣ Nat.card P₂ := by
    have hcop : Nat.Coprime 4 P₂.index :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd_idx).pow_left 2
    exact hcop.dvd_of_dvd_mul_right (hmul ▸ h4_dvd)
  have hcard_ge : 4 ≤ Fintype.card P₂ := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd Nat.card_pos h4_P₂
  let z0 : E.toAffine.Point := twoIsogenyOrigin hchar hb hdisc
  have hz0_2 : (2 : ℕ) • z0 = 0 := by
    dsimp [z0]; rw [two_nsmul, twoIsogenyOrigin_add_self hchar hb hdisc]
  have hz0_T : z0 ∈ T := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, hz0_2⟩
  let t0 : T := ⟨z0, hz0_T⟩
  have ht0_P₂ : t0 ∈ P₂ := AddCommGroup.mem_primaryComponent.mpr ⟨1, by
    rw [pow_one]; exact Subtype.ext hz0_2⟩
  let s2 : Finset P₂ := {0, ⟨t0, ht0_P₂⟩}
  have hlt_s2 : s2.card < (Finset.univ : Finset P₂).card := by
    calc s2.card ≤ 2 := Finset.card_le_two
      _ < 4 := by decide
      _ ≤ Fintype.card P₂ := hcard_ge
  obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_s2
  simp only [s2, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
  have htwo_eq (Q : E.toAffine.Point) (hQ : (2 : ℕ) • Q = 0) : Q = 0 ∨ Q = z0 := by
    cases Q with
    | zero => exact Or.inl rfl
    | some x y hns =>
      right
      rw [two_nsmul] at hQ
      have hy : y = E.toAffine.negY x y := by
        by_contra hne
        rw [Affine.Point.add_self_of_Y_ne hne] at hQ
        nomatch hQ
      have hy' : y = -y := by
        dsimp [E, twoIsogenyCurve, WeierstrassCurve.toAffine, Affine.negY] at hy
        linear_combination hy
      have hy0 : y = 0 := mul_left_cancel₀ hchar (by linear_combination hy')
      have heq := (twoIsogenyCurve_nonsingular_iff hchar hb hdisc x y).mp hns
      rw [hy0, zero_pow (by decide)] at heq
      have hfac : x * (x ^ 2 + a * x + b) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with hx0 | hquad
      · exact twoIsogenyPoint_eq_origin_of_x_eq_zero hchar hb hdisc hns hx0
      · exfalso
        have hcomp : (2 * x + a) ^ 2 = a ^ 2 - 4 * b := by linear_combination 4 * hquad
        exact hnotsq_disc ⟨2 * x + a, by linear_combination -hcomp⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp u.2
  have hex : ∃ m : ℕ, (2 ^ m) • u.1.1 = 0 := ⟨k, congrArg (fun x : T ↦ x.1) hk⟩
  let m := Nat.find hex
  have hm_spec : (2 ^ m) • u.1.1 = 0 := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with hm0 | hm1
    · rw [hm0, pow_zero, one_nsmul] at hm_spec
      exact hu_not.1 (Subtype.ext (Subtype.ext hm_spec))
    · rw [hm1, pow_one] at hm_spec
      rcases htwo_eq u.1.1 hm_spec with h0 | hz
      · exact hu_not.1 (Subtype.ext (Subtype.ext h0))
      · exact hu_not.2 (Subtype.ext (Subtype.ext hz))
  let Q : E.toAffine.Point := (2 ^ (m - 2)) • u.1.1
  have hQ_ne0 : (2 : ℕ) • Q ≠ 0 := by
    intro h0
    have hpow : (2 ^ (m - 1)) • u.1.1 = 0 := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hmul2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by rw [hm1, pow_succ']
      rw [hmul2, mul_nsmul']
      exact h0
    exact Nat.find_min hex (by omega : m - 1 < m) hpow
  have h2_2Q : (2 : ℕ) • ((2 : ℕ) • Q) = 0 := by
    have hm2 : 2 ^ m = 2 * (2 * 2 ^ (m - 2)) := by
      have h : m = (m - 2) + 2 := by omega
      conv_lhs => rw [h]
      ring
    have h4 : (2 ^ m) • u.1.1 = (2 : ℕ) • ((2 : ℕ) • Q) := by
      dsimp [Q]
      rw [hm2, mul_nsmul', mul_nsmul']
    rw [← h4, hm_spec]
  have h2Q_eq : (2 : ℕ) • Q = z0 := (htwo_eq ((2 : ℕ) • Q) h2_2Q).resolve_left hQ_ne0
  exact not_exists_two_nsmul_eq_origin_of_not_isSquare hchar hb hdisc hnotsq_b ⟨Q, h2Q_eq⟩

theorem not_four_dvd_card_torsion_level56QCurveTwist {d : ℤ} (hd : d ≠ 0) :
    ¬ (4 ∣ Nat.card (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point)) := by
  unfold level56QCurveTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 :=
    level56Twist_disc_ne_zero hd
  let _ : (twoIsogenyCurve realQuadTwoField ((d : realQuadTwoField) * (4 * sqrtTwo))
      ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have _ : Finite (AddCommGroup.torsion
      (twoIsogenyCurve realQuadTwoField ((d : realQuadTwoField) * (4 * sqrtTwo))
        ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  refine not_four_dvd_card_torsion_of_twoIsogenyCurve hb hdisc ?_ ?_
  · rintro ⟨w, hw⟩
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (4 * (d : realQuadTwoField)) ^ 2 * (1 + 2 * sqrtTwo) := by
      calc ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
            4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
          = (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
        _ = (4 * (d : realQuadTwoField)) ^ 2 * (1 + 2 * sqrtTwo) := by
            rw [level56QCurve_disc_factor_eq]; ring
    rw [hEq] at hw
    have h4d_ne : 4 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine not_isSquare_one_add_two_sqrtTwo ⟨w / (4 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h4d_ne)
    rw [hw]; field_simp [h4d_ne]
  · rintro ⟨w, hw⟩
    have hEq : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) =
        (2 * (d : realQuadTwoField)) ^ 2 * (1 - 2 * sqrtTwo) := by ring
    rw [hEq] at hw
    have h2d_ne : 2 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine not_isSquare_one_sub_two_sqrtTwo ⟨w / (2 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h2d_ne)
    rw [hw]; field_simp [h2d_ne]

theorem not_four_dvd_card_torsion_level56QCurveConjTwist {d : ℤ} (hd : d ≠ 0) :
    ¬ (4 ∣ Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point)) := by
  unfold level56QCurveConjTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero
  have hdisc : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) ≠ 0 := by
    have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_disc_factor_ne_zero
  let _ : (twoIsogenyCurve realQuadTwoField (-((d : realQuadTwoField) * (4 * sqrtTwo)))
      ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have _ : Finite (AddCommGroup.torsion
      (twoIsogenyCurve realQuadTwoField (-((d : realQuadTwoField) * (4 * sqrtTwo)))
        ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  refine not_four_dvd_card_torsion_of_twoIsogenyCurve hb hdisc ?_ ?_
  · rintro ⟨w, hw⟩
    have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
        (4 * (d : realQuadTwoField)) ^ 2 * (1 - 2 * sqrtTwo) := by
      calc (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
            4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))
          = (d : realQuadTwoField) ^ 2 * (16 * sqrtTwo ^ 2 - 16 - 32 * sqrtTwo) := by ring
        _ = (4 * (d : realQuadTwoField)) ^ 2 * (1 - 2 * sqrtTwo) := by rw [sqrtTwo_sq]; ring
    rw [hEq] at hw
    have h4d_ne : 4 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine not_isSquare_one_sub_two_sqrtTwo ⟨w / (4 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h4d_ne)
    rw [hw]; field_simp [h4d_ne]
  · rintro ⟨w, hw⟩
    have hEq : (d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) =
        (2 * (d : realQuadTwoField)) ^ 2 * (1 + 2 * sqrtTwo) := by ring
    rw [hEq] at hw
    have h2d_ne : 2 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine not_isSquare_one_add_two_sqrtTwo ⟨w / (2 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h2d_ne)
    rw [hw]; field_simp [h2d_ne]

/-! ## Section 3: Exact `3`-Division Polynomial Factorization, `ZMod 31` Cubic Irreducibility, and Absence of `3`-Torsion Across All Odd-Prime Twists (Including `q = 3`) -/

private theorem fin31_homog_cubic_pos_only_zero :
    ∀ x : Fin 31, ∀ w : Fin 31,
      (3 * (x.val : ZMod 31) ^ 3 + (6 + 16 * 8) * (x.val : ZMod 31) ^ 2 * (w.val : ZMod 31) +
        (36 - 16 * 8) * (x.val : ZMod 31) * (w.val : ZMod 31) ^ 2 +
        (72 - 32 * 8) * (w.val : ZMod 31) ^ 3) = 0 →
      x.val = 0 ∧ w.val = 0 := by
  decide

private theorem fin31_homog_cubic_neg_only_zero :
    ∀ x : Fin 31, ∀ w : Fin 31,
      (3 * (x.val : ZMod 31) ^ 3 + (6 - 16 * 8) * (x.val : ZMod 31) ^ 2 * (w.val : ZMod 31) +
        (36 + 16 * 8) * (x.val : ZMod 31) * (w.val : ZMod 31) ^ 2 +
        (72 + 32 * 8) * (w.val : ZMod 31) ^ 3) = 0 →
      x.val = 0 ∧ w.val = 0 := by
  decide

private theorem zmod31_homog_cubic_pos_only_zero (x w : ZMod 31)
    (h : 3 * x ^ 3 + (6 + 16 * 8) * x ^ 2 * w + (36 - 16 * 8) * x * w ^ 2 +
      (72 - 32 * 8) * w ^ 3 = 0) : x = 0 ∧ w = 0 := by
  let xf : Fin 31 := ⟨x.val, x.val_lt⟩
  let wf : Fin 31 := ⟨w.val, w.val_lt⟩
  have hx : (xf.val : ZMod 31) = x := ZMod.natCast_zmod_val x
  have hw : (wf.val : ZMod 31) = w := ZMod.natCast_zmod_val w
  obtain ⟨hx0, hw0⟩ := fin31_homog_cubic_pos_only_zero xf wf (by rwa [hx, hw])
  exact ⟨by rw [← hx, hx0, Nat.cast_zero], by rw [← hw, hw0, Nat.cast_zero]⟩

private theorem zmod31_homog_cubic_neg_only_zero (x w : ZMod 31)
    (h : 3 * x ^ 3 + (6 - 16 * 8) * x ^ 2 * w + (36 + 16 * 8) * x * w ^ 2 +
      (72 + 32 * 8) * w ^ 3 = 0) : x = 0 ∧ w = 0 := by
  let xf : Fin 31 := ⟨x.val, x.val_lt⟩
  let wf : Fin 31 := ⟨w.val, w.val_lt⟩
  have hx : (xf.val : ZMod 31) = x := ZMod.natCast_zmod_val x
  have hw : (wf.val : ZMod 31) = w := ZMod.natCast_zmod_val w
  obtain ⟨hx0, hw0⟩ := fin31_homog_cubic_neg_only_zero xf wf (by rwa [hx, hw])
  exact ⟨by rw [← hx, hx0, Nat.cast_zero], by rw [← hw, hw0, Nat.cast_zero]⟩

private theorem exists_int_triple_not_all_dvd_31 (t : realQuadTwoField) :
    ∃ u v w : ℤ, w ≠ 0 ∧
      ¬ ((31 : ℤ) ∣ u ∧ (31 : ℤ) ∣ v ∧ (31 : ℤ) ∣ w) ∧
      t * (w : realQuadTwoField) = (u : realQuadTwoField) + (v : realQuadTwoField) * sqrtTwo := by
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_sqrtTwo t
  let U₀ : ℤ := a.num * (b.den : ℤ)
  let V₀ : ℤ := b.num * (a.den : ℤ)
  let W₀ : ℕ := a.den * b.den
  have hW₀_pos : 0 < W₀ := Nat.mul_pos a.den_pos b.den_pos
  have hEq₀ : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
      ((W₀ : ℤ) : realQuadTwoField) =
      (U₀ : realQuadTwoField) + (V₀ : realQuadTwoField) * sqrtTwo := by
    have ha : (a : realQuadTwoField) = (a.num : realQuadTwoField) / (a.den : realQuadTwoField) := by
      exact_mod_cast (Rat.num_div_den a).symm
    have hb : (b : realQuadTwoField) = (b.num : realQuadTwoField) / (b.den : realQuadTwoField) := by
      exact_mod_cast (Rat.num_div_den b).symm
    have haden : (a.den : realQuadTwoField) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbden : (b.den : realQuadTwoField) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    dsimp [U₀, V₀, W₀]
    rw [ha, hb]
    push_cast
    field_simp [haden, hbden]
  suffices ∀ (W : ℕ), 0 < W → ∀ (U V : ℤ),
      ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
        ((W : ℤ) : realQuadTwoField) =
        (U : realQuadTwoField) + (V : realQuadTwoField) * sqrtTwo →
      ∃ u v w : ℤ, w ≠ 0 ∧
        ¬ ((31 : ℤ) ∣ u ∧ (31 : ℤ) ∣ v ∧ (31 : ℤ) ∣ w) ∧
        ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) * (w : realQuadTwoField) =
          (u : realQuadTwoField) + (v : realQuadTwoField) * sqrtTwo by
    exact this W₀ hW₀_pos U₀ V₀ hEq₀
  intro W
  refine Nat.strong_induction_on W fun W ih hWpos U V hEq ↦ ?_
  by_cases hall : (31 : ℤ) ∣ U ∧ (31 : ℤ) ∣ V ∧ (31 : ℤ) ∣ (W : ℤ)
  · rcases hall with ⟨⟨u', rfl⟩, ⟨v', rfl⟩, hw31⟩
    have hw31_nat : 31 ∣ W := Int.ofNat_dvd.mp hw31
    rcases hw31_nat with ⟨W', rfl⟩
    have hW'_pos : 0 < W' := by omega
    have hW'_lt : W' < 31 * W' := by omega
    have hEq' : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
        ((W' : ℤ) : realQuadTwoField) =
        (u' : realQuadTwoField) + (v' : realQuadTwoField) * sqrtTwo := by
      apply mul_left_cancel₀ (show (31 : realQuadTwoField) ≠ 0 by norm_num)
      calc (31 : realQuadTwoField) *
            (((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
              ((W' : ℤ) : realQuadTwoField))
          = ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
              (((31 * W' : ℕ) : ℤ) : realQuadTwoField) := by push_cast; ring
        _ = ((31 * u' : ℤ) : realQuadTwoField) + ((31 * v' : ℤ) : realQuadTwoField) * sqrtTwo := hEq
        _ = (31 : realQuadTwoField) *
              ((u' : realQuadTwoField) + (v' : realQuadTwoField) * sqrtTwo) := by push_cast; ring
    exact ih W' hW'_lt hW'_pos u' v' hEq'
  · exact ⟨U, V, (W : ℤ), Int.natCast_ne_zero.mpr hWpos.ne', hall, hEq⟩

private theorem eq_zero_and_eq_zero_of_int_add_mul_sqrtTwo {A B : ℤ}
    (h : (A : realQuadTwoField) + (B : realQuadTwoField) * sqrtTwo = 0) :
    A = 0 ∧ B = 0 := by
  have hrat : ((A : ℚ) : realQuadTwoField) + ((B : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    simpa using h
  obtain ⟨hA, hB⟩ := rat_linear_independent_sqrtTwo hrat
  exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩

theorem level56_psi3_cubic_factor_ne_zero (s : ℤ) (hs : s = 1 ∨ s = -1) (t : realQuadTwoField) :
    3 * t ^ 3 + (6 + (s : realQuadTwoField) * 16 * sqrtTwo) * t ^ 2 +
      (36 - (s : realQuadTwoField) * 16 * sqrtTwo) * t +
      (72 - (s : realQuadTwoField) * 32 * sqrtTwo) ≠ 0 := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  intro hroot
  obtain ⟨u, v, w, _, hnot31, htw⟩ := exists_int_triple_not_all_dvd_31 t
  have hhom : 3 * (t * (w : realQuadTwoField)) ^ 3 +
      (6 + (s : realQuadTwoField) * 16 * sqrtTwo) * (t * (w : realQuadTwoField)) ^ 2 *
        (w : realQuadTwoField) +
      (36 - (s : realQuadTwoField) * 16 * sqrtTwo) * (t * (w : realQuadTwoField)) *
        (w : realQuadTwoField) ^ 2 +
      (72 - (s : realQuadTwoField) * 32 * sqrtTwo) * (w : realQuadTwoField) ^ 3 = 0 := by
    linear_combination (w : realQuadTwoField) ^ 3 * hroot
  rw [htw] at hhom
  let A : ℤ := 3 * u ^ 3 + 18 * u * v ^ 2 + 6 * u ^ 2 * w + 12 * v ^ 2 * w +
    64 * s * u * v * w + 36 * u * w ^ 2 - 32 * s * v * w ^ 2 + 72 * w ^ 3
  let B : ℤ := 9 * u ^ 2 * v + 6 * v ^ 3 + 16 * s * u ^ 2 * w + 32 * s * v ^ 2 * w +
    12 * u * v * w - 16 * s * u * w ^ 2 + 36 * v * w ^ 2 - 32 * s * w ^ 3
  have hAB : (A : realQuadTwoField) + (B : realQuadTwoField) * sqrtTwo = 0 := by
    dsimp [A, B]
    push_cast
    have hcalc :
        3 * ((u : realQuadTwoField) + (v : realQuadTwoField) * sqrtTwo) ^ 3 +
          (6 + (s : realQuadTwoField) * 16 * sqrtTwo) *
            ((u : realQuadTwoField) + (v : realQuadTwoField) * sqrtTwo) ^ 2 *
            (w : realQuadTwoField) +
          (36 - (s : realQuadTwoField) * 16 * sqrtTwo) *
            ((u : realQuadTwoField) + (v : realQuadTwoField) * sqrtTwo) *
            (w : realQuadTwoField) ^ 2 +
          (72 - (s : realQuadTwoField) * 32 * sqrtTwo) * (w : realQuadTwoField) ^ 3 =
        (3 * (u : realQuadTwoField) ^ 3 + 18 * u * v ^ 2 + 6 * u ^ 2 * w + 12 * v ^ 2 * w +
          64 * s * u * v * w + 36 * u * w ^ 2 - 32 * s * v * w ^ 2 + 72 * w ^ 3) +
        (9 * u ^ 2 * v + 6 * v ^ 3 + 16 * s * u ^ 2 * w + 32 * s * v ^ 2 * w +
          12 * u * v * w - 16 * s * u * w ^ 2 + 36 * v * w ^ 2 - 32 * s * w ^ 3) * sqrtTwo := by
      have h2 : sqrtTwo ^ 2 = 2 := sqrtTwo_sq
      have h3 : sqrtTwo ^ 3 = 2 * sqrtTwo := by
        calc sqrtTwo ^ 3 = sqrtTwo ^ 2 * sqrtTwo := by ring
          _ = 2 * sqrtTwo := by rw [h2]
      ring_nf
      rw [h3, h2]
      ring
    rw [← hcalc]
    exact hhom
  obtain ⟨hA0, hB0⟩ := eq_zero_and_eq_zero_of_int_add_mul_sqrtTwo hAB
  let ubar : ZMod 31 := (u : ZMod 31)
  let vbar : ZMod 31 := (v : ZMod 31)
  let wbar : ZMod 31 := (w : ZMod 31)
  have h8sq : (8 : ZMod 31) ^ 2 = 2 := by decide
  have hpos_mod : ((A + 8 * B : ℤ) : ZMod 31) = 0 := by rw [hA0, hB0]; simp
  have hneg_mod : ((A - 8 * B : ℤ) : ZMod 31) = 0 := by rw [hA0, hB0]; simp
  have h8_id (r : ZMod 31) (hr : r ^ 2 = 2) :
      ((A : ZMod 31) + r * (B : ZMod 31)) =
      3 * (ubar + r * vbar) ^ 3 +
        (6 + (s : ZMod 31) * 16 * r) * (ubar + r * vbar) ^ 2 * wbar +
        (36 - (s : ZMod 31) * 16 * r) * (ubar + r * vbar) * wbar ^ 2 +
        (72 - (s : ZMod 31) * 32 * r) * wbar ^ 3 := by
    dsimp [A, B, ubar, vbar, wbar]
    push_cast
    have hr3 : r ^ 3 = 2 * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = 2 * r := by rw [hr]
    ring_nf
    rw [hr3, hr]
    ring
  have hp1 : 3 * (ubar + 8 * vbar) ^ 3 +
      (6 + (s : ZMod 31) * 16 * 8) * (ubar + 8 * vbar) ^ 2 * wbar +
      (36 - (s : ZMod 31) * 16 * 8) * (ubar + 8 * vbar) * wbar ^ 2 +
      (72 - (s : ZMod 31) * 32 * 8) * wbar ^ 3 = 0 := by
    have h1 := h8_id 8 h8sq
    push_cast at hpos_mod
    rwa [h1] at hpos_mod
  have hp2 : 3 * (ubar - 8 * vbar) ^ 3 +
      (6 - (s : ZMod 31) * 16 * 8) * (ubar - 8 * vbar) ^ 2 * wbar +
      (36 + (s : ZMod 31) * 16 * 8) * (ubar - 8 * vbar) * wbar ^ 2 +
      (72 + (s : ZMod 31) * 32 * 8) * wbar ^ 3 = 0 := by
    have hm8sq : (-8 : ZMod 31) ^ 2 = 2 := by decide
    have h1 := h8_id (-8) hm8sq
    push_cast at hneg_mod
    convert h1.symm.trans (by simpa [sub_eq_add_neg] using hneg_mod) using 1
    ring
  have hpair : ubar + 8 * vbar = 0 ∧ ubar - 8 * vbar = 0 ∧ wbar = 0 := by
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hp1 hp2
      obtain ⟨z1x, z1w⟩ := zmod31_homog_cubic_pos_only_zero (ubar + 8 * vbar) wbar hp1
      obtain ⟨z2x, _⟩ := zmod31_homog_cubic_neg_only_zero (ubar - 8 * vbar) wbar hp2
      exact ⟨z1x, z2x, z1w⟩
    · have hp1' : 3 * (ubar + 8 * vbar) ^ 3 +
          (6 - 16 * 8) * (ubar + 8 * vbar) ^ 2 * wbar +
          (36 + 16 * 8) * (ubar + 8 * vbar) * wbar ^ 2 +
          (72 + 32 * 8) * wbar ^ 3 = 0 := by
        rw [← hp1]; push_cast; ring
      have hp2' : 3 * (ubar - 8 * vbar) ^ 3 +
          (6 + 16 * 8) * (ubar - 8 * vbar) ^ 2 * wbar +
          (36 - 16 * 8) * (ubar - 8 * vbar) * wbar ^ 2 +
          (72 - 32 * 8) * wbar ^ 3 = 0 := by
        rw [← hp2]; push_cast; ring
      obtain ⟨z1x, z1w⟩ := zmod31_homog_cubic_neg_only_zero (ubar + 8 * vbar) wbar hp1'
      obtain ⟨z2x, _⟩ := zmod31_homog_cubic_pos_only_zero (ubar - 8 * vbar) wbar hp2'
      exact ⟨z1x, z2x, z1w⟩
  rcases hpair with ⟨hz1, hz2, hw0⟩
  have h2u : (2 : ZMod 31) * ubar = 0 := by linear_combination hz1 + hz2
  have h16v : (16 : ZMod 31) * vbar = 0 := by linear_combination hz1 - hz2
  have hu0 : ubar = 0 := (mul_eq_zero.mp h2u).resolve_left (by decide)
  have hv0 : vbar = 0 := (mul_eq_zero.mp h16v).resolve_left (by decide)
  exact hnot31 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 31).mp hu0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 31).mp hv0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd w 31).mp hw0⟩

theorem three_torsion_x_eq_on_twoIsogenyCurve {F : Type*} [Field F] [DecidableEq F]
    (hchar : (2 : F) ≠ 0) {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : F} (hns : (twoIsogenyCurve F a b).toAffine.Nonsingular x y)
    (h3 : (3 : ℕ) • Affine.Point.some x y hns = 0) :
    3 * x ^ 4 + 4 * a * x ^ 3 + 6 * b * x ^ 2 - b ^ 2 = 0 := by
  let E := twoIsogenyCurve F a b
  let P : E.toAffine.Point := Affine.Point.some x y hns
  have h2_eq_neg : (2 : ℕ) • P = -P := by
    have hsplit : (2 : ℕ) • P + P = 0 := by
      rw [← h3, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
    exact eq_neg_of_add_eq_zero_left hsplit
  have hy_ne : y ≠ E.toAffine.negY x y := by
    intro hy
    have h20 : (2 : ℕ) • P = 0 := by
      rw [two_nsmul]; exact Affine.Point.add_of_Y_eq rfl hy
    rw [h20] at h2_eq_neg
    have hP0 : P = 0 := neg_eq_zero.mp h2_eq_neg.symm
    nomatch hP0
  have hy0 : y ≠ 0 := by
    intro h0; apply hy_ne
    dsimp [E, twoIsogenyCurve, WeierstrassCurve.toAffine, Affine.negY]
    rw [h0]; ring
  have h2y_ne : 2 * y ≠ 0 := mul_ne_zero hchar hy0
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy_ne, Affine.Point.neg_some] at h2_eq_neg
  injection h2_eq_neg with hx_eq _
  have hslope : E.toAffine.slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy_ne]
    dsimp [E, twoIsogenyCurve, WeierstrassCurve.toAffine, Affine.negY]
    congr 1 <;> ring
  have hx_eq' : (E.toAffine.slope x x y y) ^ 2 - a - x - x = x := by
    unfold Affine.addX at hx_eq
    have ha1 : E.toAffine.a₁ = 0 := rfl
    have ha2 : E.toAffine.a₂ = a := rfl
    rw [ha1, ha2, zero_mul, add_zero] at hx_eq
    exact hx_eq
  rw [hslope] at hx_eq'
  have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x :=
    (twoIsogenyCurve_nonsingular_iff hchar hb hdisc x y).mp hns
  have hmul : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 * (2 * y) ^ 2 -
      (a + 3 * x) * (2 * y) ^ 2 = 0 := by
    linear_combination (2 * y) ^ 2 * hx_eq'
  have hdiv_sq : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 * (2 * y) ^ 2 =
      (3 * x ^ 2 + 2 * a * x + b) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y_ne)]
  rw [hdiv_sq, show (2 * y) ^ 2 = 4 * y ^ 2 by ring, heq] at hmul
  linear_combination -hmul

theorem not_isSquare_signedPrimeDisc_realQuadTwoField {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ IsSquare ((signedPrimeDisc q : ℤ) : realQuadTwoField) := by
  rintro ⟨w, hw⟩
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_sqrtTwo w
  have hlin : ((a ^ 2 + 2 * b ^ 2 - (signedPrimeDisc q : ℚ) : ℚ) : realQuadTwoField) +
      ((2 * a * b : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    have hexp : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
        ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) =
        (a : realQuadTwoField) ^ 2 + (b : realQuadTwoField) ^ 2 * sqrtTwo ^ 2 +
          2 * (a : realQuadTwoField) * (b : realQuadTwoField) * sqrtTwo := by ring
    rw [hexp, sqrtTwo_sq] at hw
    push_cast
    linear_combination -hw
  obtain ⟨hre, him⟩ := rat_linear_independent_sqrtTwo hlin
  have hrat_eq : (signedPrimeDisc q : ℚ) = a ^ 2 + 2 * b ^ 2 := by linarith
  have hpos_rhs : (0 : ℚ) ≤ a ^ 2 + 2 * b ^ 2 := by positivity
  unfold signedPrimeDisc at hrat_eq
  split_ifs at hrat_eq with h4
  · let _ : Fact q.Prime := ⟨hq⟩
    have hq_rat : (q : ℚ) = a ^ 2 + 2 * b ^ 2 := by exact_mod_cast hrat_eq
    rcases mul_eq_zero.mp him with h2a | hb0
    · have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left (by norm_num)
      rw [ha0, zero_pow (by decide), zero_add] at hq_rat
      have hb_ne : b ≠ 0 := by
        intro hb0; rw [hb0] at hq_rat; norm_num at hq_rat
        exact hq.ne_zero (by exact_mod_cast hq_rat)
      have hv := congrArg (padicValRat q) hq_rat
      rw [sq, padicValRat.mul (by norm_num) (mul_ne_zero hb_ne hb_ne),
        padicValRat.mul hb_ne hb_ne] at hv
      have hv2 : padicValRat q 2 = 0 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd (fun hd ↦
            hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)),
          Nat.cast_zero]
      have hvq : padicValRat q (q : ℚ) = 1 := by
        rw [padicValRat.of_nat, padicValNat.self hq.one_lt, Nat.cast_one]
      rw [hv2, hvq, zero_add] at hv
      omega
    · rw [hb0, zero_pow (by decide), mul_zero, add_zero] at hq_rat
      have ha_ne : a ≠ 0 := by
        intro ha0; rw [ha0] at hq_rat; norm_num at hq_rat
        exact hq.ne_zero (by exact_mod_cast hq_rat)
      have hv := congrArg (padicValRat q) hq_rat
      rw [sq, padicValRat.mul ha_ne ha_ne] at hv
      have hvq : padicValRat q (q : ℚ) = 1 := by
        rw [padicValRat.of_nat, padicValNat.self hq.one_lt, Nat.cast_one]
      rw [hvq] at hv
      omega
  · have hneg_rat : -(q : ℚ) = a ^ 2 + 2 * b ^ 2 := by simpa using hrat_eq
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq.pos
    linarith

theorem not_three_dvd_card_torsion_level56QCurveTwist_of_not_isSquare {d : ℤ} (hd : d ≠ 0)
    (hnotsq : ¬ IsSquare (d : realQuadTwoField)) :
    ¬ (3 ∣ Nat.card (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point)) := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  have _ : Finite (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  let _ : Fintype (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) :=
    Fintype.ofFinite _
  intro h3_dvd
  rw [Nat.card_eq_fintype_card] at h3_dvd
  obtain ⟨⟨P, hPt⟩, hord⟩ := exists_prime_addOrderOf_dvd_card 3 h3_dvd
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have ht0 : (⟨P, hPt⟩ : AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) = 0 :=
      Subtype.ext h0
    rw [ht0, addOrderOf_zero] at hord
    omega
  have h3P : (3 : ℕ) • P = 0 := by
    have h3t : (3 : ℕ) • (⟨P, hPt⟩ : AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) = 0 := by
      rw [← hord, addOrderOf_nsmul_eq_zero]
    exact congrArg Subtype.val h3t
  cases P with
  | zero => exact hP_ne0 rfl
  | some x y hns =>
    have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
      level56Twist_b_ne_zero hd
    have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 :=
      level56Twist_disc_ne_zero hd
    have hpsi := three_torsion_x_eq_on_twoIsogenyCurve
      (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc hns h3P
    let t : realQuadTwoField := x / (d : realQuadTwoField)
    have hx_dt : x = (d : realQuadTwoField) * t := by dsimp [t]; field_simp [hdK]
    rw [hx_dt] at hpsi
    have hpsi_t : 3 * t ^ 4 + 16 * sqrtTwo * t ^ 3 + 6 * (4 - 8 * sqrtTwo) * t ^ 2 -
        (4 - 8 * sqrtTwo) ^ 2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hdK)
      linear_combination hpsi
    have hfac : (t - 2) * (3 * t ^ 3 + (6 + ((1 : ℤ) : realQuadTwoField) * 16 * sqrtTwo) * t ^ 2 +
        (36 - ((1 : ℤ) : realQuadTwoField) * 16 * sqrtTwo) * t +
        (72 - ((1 : ℤ) : realQuadTwoField) * 32 * sqrtTwo)) = 0 := by
      push_cast
      have h2 : sqrtTwo ^ 2 = 2 := sqrtTwo_sq
      have hsq : (4 - 8 * sqrtTwo : realQuadTwoField) ^ 2 = 144 - 64 * sqrtTwo := by
        calc (4 - 8 * sqrtTwo : realQuadTwoField) ^ 2
            = 16 - 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
          _ = 144 - 64 * sqrtTwo := by rw [h2]; ring
      linear_combination hpsi_t + hsq
    have ht2 : t = 2 := sub_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_right (level56_psi3_cubic_factor_ne_zero 1 (Or.inl rfl) t))
    have hx2 : x = 2 * (d : realQuadTwoField) := by rw [hx_dt, ht2]; ring
    have heq : y ^ 2 = x ^ 3 + ((d : realQuadTwoField) * (4 * sqrtTwo)) * x ^ 2 +
        ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) * x :=
      (twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
        hb hdisc x y).mp hns
    rw [hx2] at heq
    have hysq : y ^ 2 = (4 * (d : realQuadTwoField)) ^ 2 * (d : realQuadTwoField) := by
      linear_combination heq
    have h4d_ne : 4 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine hnotsq ⟨y / (4 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h4d_ne)
    rw [← hysq]; field_simp [h4d_ne]

theorem not_three_dvd_card_torsion_level56QCurveConjTwist_of_not_isSquare {d : ℤ} (hd : d ≠ 0)
    (hnotsq : ¬ IsSquare (d : realQuadTwoField)) :
    ¬ (3 ∣ Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point)) := by
  let _ : (level56QCurveConjTwist d).IsElliptic := isElliptic_level56QCurveConjTwist hd
  have _ : Finite (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  let _ : Fintype (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) :=
    Fintype.ofFinite _
  intro h3_dvd
  rw [Nat.card_eq_fintype_card] at h3_dvd
  obtain ⟨⟨P, hPt⟩, hord⟩ := exists_prime_addOrderOf_dvd_card 3 h3_dvd
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have ht0 : (⟨P, hPt⟩ : AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) = 0 :=
      Subtype.ext h0
    rw [ht0, addOrderOf_zero] at hord
    omega
  have h3P : (3 : ℕ) • P = 0 := by
    have h3t : (3 : ℕ) • (⟨P, hPt⟩ : AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) = 0 := by
      rw [← hord, addOrderOf_nsmul_eq_zero]
    exact congrArg Subtype.val h3t
  cases P with
  | zero => exact hP_ne0 rfl
  | some x y hns =>
    have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hb : (d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero
    have hdisc : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) ≠ 0 := by
      have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
          4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
          (d : realQuadTwoField) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) := by ring
      rw [hEq]
      exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_disc_factor_ne_zero
    have hpsi := three_torsion_x_eq_on_twoIsogenyCurve
      (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc hns h3P
    let t : realQuadTwoField := x / (d : realQuadTwoField)
    have hx_dt : x = (d : realQuadTwoField) * t := by dsimp [t]; field_simp [hdK]
    rw [hx_dt] at hpsi
    have hpsi_t : 3 * t ^ 4 - 16 * sqrtTwo * t ^ 3 + 6 * (4 + 8 * sqrtTwo) * t ^ 2 -
        (4 + 8 * sqrtTwo) ^ 2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hdK)
      linear_combination hpsi
    have hfac : (t - 2) * (3 * t ^ 3 + (6 + ((-1 : ℤ) : realQuadTwoField) * 16 * sqrtTwo) * t ^ 2 +
        (36 - ((-1 : ℤ) : realQuadTwoField) * 16 * sqrtTwo) * t +
        (72 - ((-1 : ℤ) : realQuadTwoField) * 32 * sqrtTwo)) = 0 := by
      push_cast
      have h2 : sqrtTwo ^ 2 = 2 := sqrtTwo_sq
      have hsq : (4 + 8 * sqrtTwo : realQuadTwoField) ^ 2 = 144 + 64 * sqrtTwo := by
        calc (4 + 8 * sqrtTwo : realQuadTwoField) ^ 2
            = 16 + 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
          _ = 144 + 64 * sqrtTwo := by rw [h2]; ring
      linear_combination hpsi_t + hsq
    have ht2 : t = 2 := sub_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_right (level56_psi3_cubic_factor_ne_zero (-1) (Or.inr rfl) t))
    have hx2 : x = 2 * (d : realQuadTwoField) := by rw [hx_dt, ht2]; ring
    have heq : y ^ 2 = x ^ 3 + (-((d : realQuadTwoField) * (4 * sqrtTwo))) * x ^ 2 +
        ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) * x :=
      (twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
        hb hdisc x y).mp hns
    rw [hx2] at heq
    have hysq : y ^ 2 = (4 * (d : realQuadTwoField)) ^ 2 * (d : realQuadTwoField) := by
      linear_combination heq
    have h4d_ne : 4 * (d : realQuadTwoField) ≠ 0 := mul_ne_zero (by norm_num) hdK
    refine hnotsq ⟨y / (4 * (d : realQuadTwoField)), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h4d_ne)
    rw [← hysq]; field_simp [h4d_ne]

/-! ## Section 4: Dyadic `(√2)` Good Reduction `#W̃(𝔽₂) = 3` and Exact Torsion Orders `= 6` and `= 2` -/

private theorem dyadic_abv_two_and_sqrtTwo [Fact (Nat.Prime 2)]
    (v : PPlace realQuadTwoField 2) :
    v.val.abv (2 : realQuadTwoField) = (2 : ℝ)⁻¹ ∧
    v.val.abv sqrtTwo < 1 ∧
    Nat.card (res v.place.Completion) = 2 := by
  have habv2 : v.val.abv (2 : realQuadTwoField) = (2 : ℝ)⁻¹ := by
    have h1 : v.val.abv ((2 : ℚ) : realQuadTwoField) = ‖(2 : ℚ_[2])‖ := v.abv_ratCast 2
    have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    simpa using h1.trans h2
  have habv_sq : (v.val.abv sqrtTwo) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [← map_pow, sqrtTwo_sq, habv2]
  have habv_lt1 : v.val.abv sqrtTwo < 1 := by
    by_contra hge
    push Not at hge
    have hsq_ge : (1 : ℝ) ≤ (v.val.abv sqrtTwo) ^ 2 := by nlinarith
    rw [habv_sq] at hsq_ge
    norm_num at hsq_ge
  refine ⟨habv2, habv_lt1, ?_⟩
  rw [PPlace.card_res, v.val.absNorm_eq, v.property]
  have hdeg_le : v.val.deg ≤ 2 := by
    rw [← PPlace.card_fiber v (PadicAlgCl 2)]
    let ev := RingHom.equivRatAlgHom (R := realQuadTwoField) (S := PadicAlgCl 2)
    have _ : Finite (realQuadTwoField →ₐ[ℚ] PadicAlgCl 2) :=
      Finite.of_fintype (realQuadTwoField →ₐ[ℚ] PadicAlgCl 2)
    have _ : Finite (realQuadTwoField →+* PadicAlgCl 2) := Finite.of_equiv _ ev.symm
    let _ : Fintype (realQuadTwoField →+* PadicAlgCl 2) := Fintype.ofFinite _
    calc Nat.card {σ : realQuadTwoField →+* PadicAlgCl 2 // PPlace.ofHom 2 σ = v}
        ≤ Nat.card (realQuadTwoField →+* PadicAlgCl 2) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (realQuadTwoField →ₐ[ℚ] PadicAlgCl 2) := Nat.card_congr ev
      _ = Module.finrank ℚ realQuadTwoField := by
          rw [Nat.card_eq_fintype_card, AlgHom.card]
      _ = 2 := finrank_realQuadTwoField
  -- Exclude `v.val.e = 1` using `(v.val.abv sqrtTwo)^2 = 2⁻¹`!
  have he_ne1 : v.val.e ≠ 1 := by
    intro he1
    have hstep : v.val.step = 2 := by
      have hp := v.val.step_pow_e
      rw [he1, pow_one, v.property] at hp
      exact_mod_cast hp
    have hval_eq := v.val.abv_eq_val sqrtTwo
    have hv_ne0 : v.val.valuation realQuadTwoField sqrtTwo ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr sqrtTwo_ne_zero
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv_ne0
    let n : ℤ := Multiplicative.toAdd m
    have hexp : v.val.valuation realQuadTwoField sqrtTwo = WithZero.exp n := hm.symm
    rw [hexp, FinPlace.valToReal_exp, hstep] at hval_eq
    have h2n : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ)⁻¹ := by rwa [← hval_eq]
    have h2n' : (2 : ℝ) ^ (n + n) = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sq, h2n]
      norm_num
    have hinj : n + n = -1 :=
      (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp h2n'
    omega
  have he_pos := v.val.e_pos
  have he_ge2 : 2 ≤ v.val.e := by omega
  have hf_pos := v.val.f_pos
  have hdeg_eq : v.val.e * v.val.f = v.val.deg := rfl
  have hf1 : v.val.f = 1 := by nlinarith
  rw [hf1, pow_one]

/-- Over a field `k_v` with `Nat.card k_v = 2`, any Weierstrass curve `R` with `R.a₁ = 0`,
`R.a₂ = 1`, `R.a₃ = 1`, `R.a₄ = 1` has exact point count `Nat.card R.toAffine.Point = 3`. -/
private theorem card_reduced_curve_eq_three {F : Type*} [Field F] (hcard : Nat.card F = 2)
    (R : WeierstrassCurve F) [R.IsElliptic]
    (ha₁ : R.a₁ = 0) (ha₂ : R.a₂ = 1) (ha₃ : R.a₃ = 1) (ha₄ : R.a₄ = 1) :
    Nat.card R.toAffine.Point = 3 := by
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  have hfcard : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have huniv : (Finset.univ : Finset F) = {0, 1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hfcard, Finset.card_pair zero_ne_one]
  have hmem01 (x : F) : x = 0 ∨ x = 1 := by
    have hx : x ∈ ({0, 1} : Finset F) := huniv ▸ Finset.mem_univ x
    simpa using hx
  have h11 : (1 : F) + 1 = 0 := by
    rcases hmem01 (1 + 1) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (add_left_cancel (h1.trans (add_zero 1).symm))
  have hchar2 (x : F) : x + x = 0 := by
    rcases hmem01 x with rfl | rfl
    · simp
    · exact h11
  let c : F := R.a₆
  have heq_iff (x y : F) : R.toAffine.Equation x y ↔ x = c := by
    rw [Affine.equation_iff]
    change y ^ 2 + R.a₁ * x * y + R.a₃ * y = x ^ 3 + R.a₂ * x ^ 2 + R.a₄ * x + c ↔ x = c
    rw [ha₁, ha₂, ha₃, ha₄]
    have hy0 : y ^ 2 + 0 * x * y + 1 * y = 0 := by
      rcases hmem01 y with rfl | rfl <;> simp [h11]
    rw [hy0]
    rcases hmem01 x with rfl | rfl <;> rcases hmem01 c with hc | hc <;>
      simp [hc, h11, zero_ne_one, one_ne_zero]
  have hns0 : R.toAffine.Nonsingular c 0 :=
    R.toAffine.equation_iff_nonsingular.mp ((heq_iff c 0).mpr rfl)
  have hns1 : R.toAffine.Nonsingular c 1 :=
    R.toAffine.equation_iff_nonsingular.mp ((heq_iff c 1).mpr rfl)
  let P₀ : R.toAffine.Point := 0
  let P₁ : R.toAffine.Point := Affine.Point.some c 0 hns0
  let P₂ : R.toAffine.Point := Affine.Point.some c 1 hns1
  let f : Fin 3 → R.toAffine.Point
    | ⟨0, _⟩ => P₀
    | ⟨1, _⟩ => P₁
    | ⟨2, _⟩ => P₂
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      interval_cases i <;> interval_cases j <;> try rfl
      · dsimp [f, P₀, P₁] at hij; nomatch hij
      · dsimp [f, P₀, P₂] at hij; nomatch hij
      · dsimp [f, P₀, P₁] at hij; nomatch hij
      · dsimp [f, P₁, P₂] at hij
        injection hij with _ hy
        exact (zero_ne_one hy).elim
      · dsimp [f, P₀, P₂] at hij; nomatch hij
      · dsimp [f, P₁, P₂] at hij
        injection hij with _ hy
        exact (one_ne_zero hy).elim
    · intro P
      cases P with
      | zero => exact ⟨⟨0, by decide⟩, rfl⟩
      | some x y hns =>
        have hxc : x = c := (heq_iff x y).mp hns.1
        subst hxc
        rcases hmem01 y with rfl | rfl
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- For any curve `W` over `K = ℚ(√2)` having integral coefficients at the dyadic place `v ∣ 2`,
unit discriminant `‖W.Δ‖_v = 1`, and reduced coefficients `(0, 1, 1, 1, *)` modulo `(√2)`, every
finite-order point `P ∈ W(K)` killed by an odd integer `m` (`¬ 2 ∣ m`) satisfies `3 • P = 0`, and
`{P : W(K) // 3 • P = 0}` has cardinality dividing `3` (`≤ 3`, hence no element of order `9` and
no prime `p ≥ 5` dividing `#W(K)_tors`). -/
private theorem odd_torsion_dvd_three_of_dyadic_good_model
    (W : WeierstrassCurve realQuadTwoField) [W.IsElliptic]
    (hgood_all : let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ∀ v : PPlace realQuadTwoField 2,
        let L := v.place.Completion
        ‖algebraMap realQuadTwoField L W.a₁‖ < 1 ∧
        ‖algebraMap realQuadTwoField L (W.a₂ - 1)‖ < 1 ∧
        W.a₃ = 1 ∧
        ‖algebraMap realQuadTwoField L (W.a₄ - 1)‖ < 1 ∧
        ‖algebraMap realQuadTwoField L W.a₆‖ ≤ 1 ∧
        ‖algebraMap realQuadTwoField L W.Δ‖ = 1) :
    (∀ (p : ℕ), p.Prime → p ∣ Nat.card (AddCommGroup.torsion W.toAffine.Point) →
      p = 2 ∨ p = 3) ∧
    ¬ (9 ∣ Nat.card (AddCommGroup.torsion W.toAffine.Point)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : PPlace realQuadTwoField 2 := Classical.arbitrary _
  let L := v.place.Completion
  let O := integers L
  obtain ⟨_, _, hcard_res⟩ := dyadic_abv_two_and_sqrtTwo v
  obtain ⟨ha₁_lt, ha₂_lt, ha₃_eq, ha₄_lt, ha₆_le, hΔ_eq⟩ := hgood_all v
  have ha₂_le : ‖algebraMap realQuadTwoField L W.a₂‖ ≤ 1 := by
    rw [show algebraMap realQuadTwoField L W.a₂ =
        algebraMap realQuadTwoField L (W.a₂ - 1) + 1 by simp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha₂_lt.le (by simp))
  have ha₄_le : ‖algebraMap realQuadTwoField L W.a₄‖ ≤ 1 := by
    rw [show algebraMap realQuadTwoField L W.a₄ =
        algebraMap realQuadTwoField L (W.a₄ - 1) + 1 by simp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha₄_lt.le (by simp))
  have hgood : integralGoodModelAt W v.place := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← v.place.norm_algebraMap]; exact ha₁_lt.le
    · rw [← v.place.norm_algebraMap]; exact ha₂_le
    · rw [ha₃_eq, map_one]
    · rw [← v.place.norm_algebraMap]; exact ha₄_le
    · rw [← v.place.norm_algebraMap]; exact ha₆_le
    · rw [← v.place.norm_algebraMap]; exact hΔ_eq
  let V : WeierstrassCurve L := W.baseChange L
  have _ : V.IsElliptic := by dsimp [V]; infer_instance
  have hGood : V.HasGoodReduction O := completionGoodReduction_of_smallCoeffs v W hgood
  have _ : V.IsMinimal O := hGood.toIsMinimal
  let _ : V.IsIntegral O := inferInstance
  have _ : (V.reduction O).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction O).mp hGood
  have hMV : (V.integralModel O).map (algebraMap O L) = V := baseChange_integralModel_eq O V
  -- Identify the reduced coefficients `(V.reduction O).a₁, a₂, a₃, a₄`!
  have hred_a₁ : (V.reduction O).a₁ = 0 := by
    change residue O (V.integralModel O).a₁ = 0
    rw [residue_eq_zero_iff_norm]
    have h1 : ((V.integralModel O).a₁ : L) = algebraMap realQuadTwoField L W.a₁ := by
      change ((V.integralModel O).map (algebraMap O L)).a₁ = V.a₁
      rw [hMV]
    change ‖((V.integralModel O).a₁ : L)‖ < 1
    rwa [h1]
  have hred_a₂ : (V.reduction O).a₂ = 1 := by
    change residue O (V.integralModel O).a₂ = 1
    rw [← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff_norm]
    have h1 : (((V.integralModel O).a₂ - 1 : O) : L) =
        algebraMap realQuadTwoField L (W.a₂ - 1) := by
      rw [map_sub, map_one]
      change (((V.integralModel O).map (algebraMap O L)).a₂ : L) - 1 = V.a₂ - 1
      rw [hMV]
    change ‖(((V.integralModel O).a₂ - 1 : O) : L)‖ < 1
    rwa [h1]
  have hred_a₃ : (V.reduction O).a₃ = 1 := by
    change residue O (V.integralModel O).a₃ = 1
    have h1 : (V.integralModel O).a₃ = 1 := by
      apply Subtype.ext
      change ((V.integralModel O).map (algebraMap O L)).a₃ = (1 : L)
      rw [hMV]; change algebraMap realQuadTwoField L W.a₃ = 1
      rw [ha₃_eq, map_one]
    rw [h1, map_one]
  have hred_a₄ : (V.reduction O).a₄ = 1 := by
    change residue O (V.integralModel O).a₄ = 1
    rw [← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff_norm]
    have h1 : (((V.integralModel O).a₄ - 1 : O) : L) =
        algebraMap realQuadTwoField L (W.a₄ - 1) := by
      rw [map_sub, map_one]
      change (((V.integralModel O).map (algebraMap O L)).a₄ : L) - 1 = V.a₄ - 1
      rw [hMV]
    change ‖(((V.integralModel O).a₄ - 1 : O) : L)‖ < 1
    rwa [h1]
  have hcard3 : Nat.card (V.reduction O).toAffine.Point = 3 :=
    card_reduced_curve_eq_three hcard_res (V.reduction O) hred_a₁ hred_a₂ hred_a₃ hred_a₄
  -- Build the global-to-residue smooth reduction homomorphism `redK : W(K) →+ W̃(k_v)`!
  have hmem (P : V.toAffine.Point) : P ∈ placeNativeSmoothReductionSubgroup v V := by
    cases P with
    | zero => exact (placeNativeSmoothReductionSubgroup v V).zero_mem
    | some _ _ h =>
      exact some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction v V hGood h
  let redL : V.toAffine.Point →+ (V.reduction O).toAffine.Point :=
    { toFun := fun P => placeNativeSmoothReductionHom v V ⟨P, hmem P⟩
      map_zero' := map_zero (placeNativeSmoothReductionHom v V)
      map_add' := fun P Q => map_add (placeNativeSmoothReductionHom v V) ⟨P, hmem P⟩ ⟨Q, hmem Q⟩ }
  let redK : W.toAffine.Point →+ (V.reduction O).toAffine.Point :=
    redL.comp (baseChangePointHom L W)
  have hker_odd (P : W.toAffine.Point) {m : ℕ} (hm : ¬ 2 ∣ m) (hmP : m • P = 0)
      (hred0 : redK P = 0) : P = 0 := by
    have hdisc : baseChangePointHom L W P ∈ placeNativeFormalDisc v V :=
      (nativeSmoothReduction_eq_zero_iff V ⟨baseChangePointHom L W P, hmem _⟩).mp hred0
    let Q : placeNativeFormalDisc v V := ⟨baseChangePointHom L W P, hdisc⟩
    have hmQ : placeNativeFormalDiscMulEquiv v V m hm Q = 0 := by
      rw [placeNativeFormalDiscMulEquiv_apply]
      apply Subtype.ext
      change m • baseChangePointHom L W P = 0
      rw [← map_nsmul, hmP, map_zero]
    have hQ0 : Q = 0 := (placeNativeFormalDiscMulEquiv v V m hm).injective
      (hmQ.trans (map_zero _).symm)
    exact baseChangePointHom_injective L W
      ((congrArg Subtype.val hQ0).trans (map_zero (baseChangePointHom L W)).symm)
  have _ : Finite (V.reduction O).toAffine.Point :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (V.reduction O).toAffine.Point := Fintype.ofFinite _
  have hfcard3 : Fintype.card (V.reduction O).toAffine.Point = 3 := by
    rwa [← Nat.card_eq_fintype_card]
  have h3_red (P : W.toAffine.Point) : (3 : ℕ) • redK P = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (x := redK P)
    rw [hcard3] at hk
    rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero]
  have h3_of_odd (P : W.toAffine.Point) {m : ℕ} (hm : ¬ 2 ∣ m) (hmP : m • P = 0) :
      (3 : ℕ) • P = 0 := by
    refine hker_odd ((3 : ℕ) • P) hm ?_ ?_
    · rw [← mul_nsmul', mul_comm, mul_nsmul', hmP, nsmul_zero]
    · rw [map_nsmul, h3_red]
  have _ : Finite (AddCommGroup.torsion W.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  let T := AddCommGroup.torsion W.toAffine.Point
  let _ : Fintype T := Fintype.ofFinite T
  constructor
  · intro p hp hdvd
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hm : ¬ 2 ∣ p := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
      rw [Nat.card_eq_fintype_card] at hdvd
      obtain ⟨t, hord⟩ := exists_prime_addOrderOf_dvd_card p hdvd
      have hp_t : p • t.1 = 0 := by
        have hpt : p • t = 0 := by rw [← hord, addOrderOf_nsmul_eq_zero]
        exact congrArg Subtype.val hpt
      have h3t : (3 : ℕ) • t = 0 := Subtype.ext (h3_of_odd t.1 hm hp_t)
      have hdvd3 : p ∣ 3 := by
        rw [← hord]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3t
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hdvd3
  · intro h9_dvd
    let P₃ := AddCommGroup.primaryComponent T 3
    let _ : Fintype P₃ := Fintype.ofFinite P₃
    have hmul : Nat.card P₃ * P₃.index = Nat.card T := AddSubgroup.card_mul_index P₃
    have hnot3_idx : ¬ (3 ∣ P₃.index) := by
      intro hdvd
      let _ : Fintype (T ⧸ P₃) := Fintype.ofFinite (T ⧸ P₃)
      have hdvd' : 3 ∣ Fintype.card (T ⧸ P₃) := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 3 hdvd'
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective P₃ q
      have h3q : (3 : ℕ) • QuotientAddGroup.mk' P₃ t = 0 := by
        rw [← hq, addOrderOf_nsmul_eq_zero]
      rw [← map_nsmul] at h3q
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp
        ((QuotientAddGroup.eq_zero_iff _).mp h3q)
      have htP : t ∈ P₃ := AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by
        rw [pow_succ, mul_comm, mul_nsmul, hk]⟩
      have hq0 : QuotientAddGroup.mk' P₃ t = 0 := (QuotientAddGroup.eq_zero_iff t).mpr htP
      rw [hq0, addOrderOf_zero] at hq
      omega
    have h9_P₃ : 9 ∣ Nat.card P₃ := by
      have hcop : Nat.Coprime 9 P₃.index :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3_idx).pow_left 2
      exact hcop.dvd_of_dvd_mul_right (hmul ▸ h9_dvd)
    have hge9 : 9 ≤ Nat.card P₃ := Nat.le_of_dvd Nat.card_pos h9_P₃
    -- Yet `redK` restricted to `P₃` is injective into `(V.reduction O).toAffine.Point` (size `3`)!
    have hinj : Function.Injective (fun u : P₃ ↦ redK u.1.1) := by
      intro u₁ u₂ heq
      obtain ⟨k₁, hk₁⟩ := AddCommGroup.mem_primaryComponent.mp u₁.2
      obtain ⟨k₂, hk₂⟩ := AddCommGroup.mem_primaryComponent.mp u₂.2
      let m : ℕ := 3 ^ (k₁ + k₂)
      have hm_odd : ¬ 2 ∣ m := by
        dsimp [m]
        intro hd
        have hd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
        omega
      have hm_diff : m • (u₁.1.1 - u₂.1.1) = 0 := by
        rw [nsmul_sub]
        have h1 : m • u₁.1.1 = 0 := by
          dsimp [m]; rw [pow_add, mul_comm, mul_nsmul',
            show (3 ^ k₁) • u₁.1.1 = 0 from congrArg (fun x : T ↦ x.1) hk₁, nsmul_zero]
        have h2 : m • u₂.1.1 = 0 := by
          dsimp [m]; rw [pow_add, mul_nsmul',
            show (3 ^ k₂) • u₂.1.1 = 0 from congrArg (fun x : T ↦ x.1) hk₂, nsmul_zero]
        rw [h1, h2, sub_self]
      have hred_diff : redK (u₁.1.1 - u₂.1.1) = 0 := by
        dsimp only at heq
        rw [map_sub, heq, sub_self]
      have h0 := hker_odd (u₁.1.1 - u₂.1.1) hm_odd hm_diff hred_diff
      exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
    have hle3 : Nat.card P₃ ≤ 3 := by
      rw [← hcard3]
      exact Nat.card_le_card_of_injective _ hinj
    omega

private theorem dyadic_norm_zsqrt2_le_one [Fact (Nat.Prime 2)]
    (v : PPlace realQuadTwoField 2) (a b : ℤ) :
    ‖algebraMap realQuadTwoField v.place.Completion
      ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo)‖ ≤ 1 := by
  let L := v.place.Completion
  obtain ⟨_, habv_sq2, _⟩ := dyadic_abv_two_and_sqrtTwo v
  have hnorm_s : ‖algebraMap realQuadTwoField L sqrtTwo‖ ≤ 1 := by
    rw [v.place.norm_algebraMap]; exact habv_sq2.le
  rw [map_add, map_mul, map_intCast, map_intCast]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact IsUltrametricDist.norm_intCast_le_one L a
  · rw [norm_mul]
    calc ‖(b : L)‖ * ‖algebraMap realQuadTwoField L sqrtTwo‖
        ≤ 1 * 1 := mul_le_mul (IsUltrametricDist.norm_intCast_le_one L b) hnorm_s
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem dyadic_good_hypotheses_level56MinimalTwist (k : ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ v : PPlace realQuadTwoField 2,
      let L := v.place.Completion
      ‖algebraMap realQuadTwoField L (level56MinimalTwist k).a₁‖ < 1 ∧
      ‖algebraMap realQuadTwoField L ((level56MinimalTwist k).a₂ - 1)‖ < 1 ∧
      (level56MinimalTwist k).a₃ = 1 ∧
      ‖algebraMap realQuadTwoField L ((level56MinimalTwist k).a₄ - 1)‖ < 1 ∧
      ‖algebraMap realQuadTwoField L (level56MinimalTwist k).a₆‖ ≤ 1 ∧
      ‖algebraMap realQuadTwoField L (level56MinimalTwist k).Δ‖ = 1 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro v
  let L := v.place.Completion
  obtain ⟨habv2, habv_sq2, _⟩ := dyadic_abv_two_and_sqrtTwo v
  have hnorm2 : ‖algebraMap realQuadTwoField L 2‖ = (2 : ℝ)⁻¹ := by
    rw [v.place.norm_algebraMap]; exact habv2
  have hnorm_s : ‖algebraMap realQuadTwoField L sqrtTwo‖ < 1 := by
    rw [v.place.norm_algebraMap]; exact habv_sq2
  have hint_le (z : ℤ) : ‖(z : L)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one L z
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp [level56MinimalTwist]; exact hnorm_s
  · dsimp [level56MinimalTwist]
    rw [add_sub_cancel_left, map_mul, map_intCast, norm_mul]
    calc ‖((1 + 4 * k : ℤ) : L)‖ * ‖algebraMap realQuadTwoField L sqrtTwo‖
        ≤ 1 * ‖algebraMap realQuadTwoField L sqrtTwo‖ :=
          mul_le_mul_of_nonneg_right (hint_le _) (norm_nonneg _)
      _ < 1 := by linarith
  · dsimp [level56MinimalTwist]
    have hsub : 1 + 2 * (k : realQuadTwoField) + (4 - 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2 - 1 =
        2 * (((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((-4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo) := by
      push_cast; ring
    rw [hsub, map_mul, norm_mul, hnorm2]
    have hle := dyadic_norm_zsqrt2_le_one v (k + 2 * k ^ 2) (-4 * k ^ 2)
    have hnn : 0 ≤ ‖algebraMap realQuadTwoField L
        (((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((-4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo)‖ := norm_nonneg _
    linarith
  · dsimp [level56MinimalTwist]
    have heq : (1 - sqrtTwo) * (k : realQuadTwoField) +
        (2 - 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2 =
        ((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((-k - 4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo := by
      push_cast; ring
    rw [heq]
    exact dyadic_norm_zsqrt2_le_one v (k + 2 * k ^ 2) (-k - 4 * k ^ 2)
  · rw [level56MinimalTwist_Δ, map_mul, map_pow, norm_mul, norm_pow]
    have h1 : ‖algebraMap realQuadTwoField L ((1 + 4 * k : ℤ) : realQuadTwoField)‖ = 1 := by
      have hsplit : ((1 + 4 * k : ℤ) : realQuadTwoField) =
          1 + 2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo) := by
        push_cast; ring
      rw [hsplit, map_add, map_one]
      have hle : ‖algebraMap realQuadTwoField L
          (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo)‖ ≤ 1 :=
        dyadic_norm_zsqrt2_le_one v (2 * k) 0
      have hlt : ‖algebraMap realQuadTwoField L
          (2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo))‖ < ‖(1 : L)‖ := by
        rw [map_mul, norm_mul, hnorm2, norm_one]
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt (by norm_num)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
      have hlt' : ‖algebraMap realQuadTwoField L
          (2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo))‖ ≤ 1 := by
        rw [norm_one] at hlt; exact hlt.le
      exact max_eq_left hlt'
    have h2 : ‖algebraMap realQuadTwoField L (-7 + 14 * sqrtTwo)‖ = 1 := by
      have hsplit : (-7 + 14 * sqrtTwo : realQuadTwoField) =
          1 + 2 * (((-4 : ℤ) : realQuadTwoField) + ((7 : ℤ) : realQuadTwoField) * sqrtTwo) := by
        push_cast; ring
      rw [hsplit, map_add, map_one]
      have hle : ‖algebraMap realQuadTwoField L
          (((-4 : ℤ) : realQuadTwoField) + ((7 : ℤ) : realQuadTwoField) * sqrtTwo)‖ ≤ 1 :=
        dyadic_norm_zsqrt2_le_one v (-4) 7
      have hlt : ‖algebraMap realQuadTwoField L
          (2 * (((-4 : ℤ) : realQuadTwoField) + ((7 : ℤ) : realQuadTwoField) * sqrtTwo))‖ < ‖(1 : L)‖ := by
        rw [map_mul, norm_mul, hnorm2, norm_one]
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt (by norm_num)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
      have hlt' : ‖algebraMap realQuadTwoField L
          (2 * (((-4 : ℤ) : realQuadTwoField) + ((7 : ℤ) : realQuadTwoField) * sqrtTwo))‖ ≤ 1 := by
        rw [norm_one] at hlt; exact hlt.le
      exact max_eq_left hlt'
    rw [h1, h2, one_pow, mul_one]

private theorem dyadic_good_hypotheses_level56MinimalConjTwist (k : ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ v : PPlace realQuadTwoField 2,
      let L := v.place.Completion
      ‖algebraMap realQuadTwoField L (level56MinimalConjTwist k).a₁‖ < 1 ∧
      ‖algebraMap realQuadTwoField L ((level56MinimalConjTwist k).a₂ - 1)‖ < 1 ∧
      (level56MinimalConjTwist k).a₃ = 1 ∧
      ‖algebraMap realQuadTwoField L ((level56MinimalConjTwist k).a₄ - 1)‖ < 1 ∧
      ‖algebraMap realQuadTwoField L (level56MinimalConjTwist k).a₆‖ ≤ 1 ∧
      ‖algebraMap realQuadTwoField L (level56MinimalConjTwist k).Δ‖ = 1 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro v
  let L := v.place.Completion
  obtain ⟨habv2, habv_sq2, _⟩ := dyadic_abv_two_and_sqrtTwo v
  have hnorm2 : ‖algebraMap realQuadTwoField L 2‖ = (2 : ℝ)⁻¹ := by
    rw [v.place.norm_algebraMap]; exact habv2
  have hnorm_s : ‖algebraMap realQuadTwoField L sqrtTwo‖ < 1 := by
    rw [v.place.norm_algebraMap]; exact habv_sq2
  have hint_le (z : ℤ) : ‖(z : L)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one L z
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp [level56MinimalConjTwist]; rw [map_neg, norm_neg]; exact hnorm_s
  · dsimp [level56MinimalConjTwist]
    have hsub : 1 - ((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo - 1 =
        -(((1 + 4 * k : ℤ) : realQuadTwoField) * sqrtTwo) := by ring
    rw [hsub, map_neg, norm_neg, map_mul, map_intCast, norm_mul]
    calc ‖((1 + 4 * k : ℤ) : L)‖ * ‖algebraMap realQuadTwoField L sqrtTwo‖
        ≤ 1 * ‖algebraMap realQuadTwoField L sqrtTwo‖ :=
          mul_le_mul_of_nonneg_right (hint_le _) (norm_nonneg _)
      _ < 1 := by linarith
  · dsimp [level56MinimalConjTwist]
    have hsub : 1 + 2 * (k : realQuadTwoField) + (4 + 8 * sqrtTwo) * (k : realQuadTwoField) ^ 2 - 1 =
        2 * (((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo) := by
      push_cast; ring
    rw [hsub, map_mul, norm_mul, hnorm2]
    have hle := dyadic_norm_zsqrt2_le_one v (k + 2 * k ^ 2) (4 * k ^ 2)
    have hnn : 0 ≤ ‖algebraMap realQuadTwoField L
        (((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo)‖ := norm_nonneg _
    linarith
  · dsimp [level56MinimalConjTwist]
    have heq : (1 + sqrtTwo) * (k : realQuadTwoField) +
        (2 + 4 * sqrtTwo) * (k : realQuadTwoField) ^ 2 =
        ((k + 2 * k ^ 2 : ℤ) : realQuadTwoField) +
          ((k + 4 * k ^ 2 : ℤ) : realQuadTwoField) * sqrtTwo := by
      push_cast; ring
    rw [heq]
    exact dyadic_norm_zsqrt2_le_one v (k + 2 * k ^ 2) (k + 4 * k ^ 2)
  · rw [level56MinimalConjTwist_Δ, map_mul, map_pow, norm_mul, norm_pow]
    have h1 : ‖algebraMap realQuadTwoField L ((1 + 4 * k : ℤ) : realQuadTwoField)‖ = 1 := by
      have hsplit : ((1 + 4 * k : ℤ) : realQuadTwoField) =
          1 + 2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo) := by
        push_cast; ring
      rw [hsplit, map_add, map_one]
      have hle : ‖algebraMap realQuadTwoField L
          (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo)‖ ≤ 1 :=
        dyadic_norm_zsqrt2_le_one v (2 * k) 0
      have hlt : ‖algebraMap realQuadTwoField L
          (2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo))‖ < ‖(1 : L)‖ := by
        rw [map_mul, norm_mul, hnorm2, norm_one]
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt (by norm_num)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
      have hlt' : ‖algebraMap realQuadTwoField L
          (2 * (((2 * k : ℤ) : realQuadTwoField) + ((0 : ℤ) : realQuadTwoField) * sqrtTwo))‖ ≤ 1 := by
        rw [norm_one] at hlt; exact hlt.le
      exact max_eq_left hlt'
    have h2 : ‖algebraMap realQuadTwoField L (-7 - 14 * sqrtTwo)‖ = 1 := by
      have hsplit : (-7 - 14 * sqrtTwo : realQuadTwoField) =
          1 + 2 * (((-4 : ℤ) : realQuadTwoField) + ((-7 : ℤ) : realQuadTwoField) * sqrtTwo) := by
        push_cast; ring
      rw [hsplit, map_add, map_one]
      have hle : ‖algebraMap realQuadTwoField L
          (((-4 : ℤ) : realQuadTwoField) + ((-7 : ℤ) : realQuadTwoField) * sqrtTwo)‖ ≤ 1 :=
        dyadic_norm_zsqrt2_le_one v (-4) (-7)
      have hlt : ‖algebraMap realQuadTwoField L
          (2 * (((-4 : ℤ) : realQuadTwoField) + ((-7 : ℤ) : realQuadTwoField) * sqrtTwo))‖ < ‖(1 : L)‖ := by
        rw [map_mul, norm_mul, hnorm2, norm_one]
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt (by norm_num)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one]
      have hlt' : ‖algebraMap realQuadTwoField L
          (2 * (((-4 : ℤ) : realQuadTwoField) + ((-7 : ℤ) : realQuadTwoField) * sqrtTwo))‖ ≤ 1 := by
        rw [norm_one] at hlt; exact hlt.le
      exact max_eq_left hlt'
    rw [h1, h2, one_pow, mul_one]

/-- Arithmetic divisibility helper: any positive `N : ℕ` with `2 ∣ N`, `¬ 4 ∣ N`, `¬ 9 ∣ N`, and
every prime divisor of `N` in `{2, 3}` satisfies `N = 2` (if `¬ 3 ∣ N`) and `N = 6` (if `6 ∣ N`). -/
private theorem eq_two_or_six_of_two_three_bounds {N : ℕ} (hpos : 0 < N)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ N → p = 2 ∨ p = 3)
    (hnot4 : ¬ 4 ∣ N) (hnot9 : ¬ 9 ∣ N) :
    N ∣ 6 := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; decide
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      rcases hprimes p hp hpdvd with rfl | rfl
      · rcases hpdvd with ⟨m, rfl⟩
        have hm_pos : 0 < m := by omega
        have hnot2_m : ¬ 2 ∣ m := fun ⟨r, hr⟩ ↦ hnot4 ⟨r, by linarith⟩
        by_cases hm1 : m = 1
        · subst hm1; decide
        · obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm1
          have hq3 : q = 3 := (hprimes q hq (dvd_mul_of_dvd_right hqdvd 2)).resolve_left
            (fun hq2 ↦ hnot2_m (hq2 ▸ hqdvd))
          subst hq3
          rcases hqdvd with ⟨r, rfl⟩
          have hr1 : r = 1 := by
            by_contra hr_ne1
            obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd hr_ne1
            rcases hprimes s hs (by
              obtain ⟨t, rfl⟩ := hsdvd; exact ⟨2 * 3 * t, by ring⟩) with rfl | rfl
            · obtain ⟨t, rfl⟩ := hsdvd; exact hnot4 ⟨3 * t, by ring⟩
            · obtain ⟨t, rfl⟩ := hsdvd; exact hnot9 ⟨2 * t, by ring⟩
          subst hr1; decide
      · rcases hpdvd with ⟨m, rfl⟩
        have hm_pos : 0 < m := by omega
        have hnot3_m : ¬ 3 ∣ m := fun ⟨r, hr⟩ ↦ hnot9 ⟨r, by linarith⟩
        by_cases hm1 : m = 1
        · subst hm1; decide
        · obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm1
          have hq2 : q = 2 := (hprimes q hq (dvd_mul_of_dvd_right hqdvd 3)).resolve_right
            (fun hq3 ↦ hnot3_m (hq3 ▸ hqdvd))
          subst hq2
          rcases hqdvd with ⟨r, rfl⟩
          have hr1 : r = 1 := by
            by_contra hr_ne1
            obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd hr_ne1
            rcases hprimes s hs (by
              obtain ⟨t, rfl⟩ := hsdvd; exact ⟨3 * 2 * t, by ring⟩) with rfl | rfl
            · obtain ⟨t, rfl⟩ := hsdvd; exact hnot4 ⟨3 * t, by ring⟩
            · obtain ⟨t, rfl⟩ := hsdvd; exact hnot9 ⟨2 * t, by ring⟩
          subst hr1; decide

/-- For every `k : ℤ`, `#W_{56}^{(1 + 4 k)}(ℚ(√2))_tors ∣ 6` and
`#σ(W_{56}^{(1 + 4 k)})(ℚ(√2))_tors ∣ 6`. -/
theorem card_torsion_level56QCurveTwist_dvd_six (k : ℤ) :
    Nat.card (AddCommGroup.torsion (level56QCurveTwist (1 + 4 * k)).toAffine.Point) ∣ 6 := by
  have hk : (1 + 4 * k : ℤ) ≠ 0 := by omega
  let _ : (level56QCurveTwist (1 + 4 * k)).IsElliptic := isElliptic_level56QCurveTwist hk
  let _ : (level56MinimalTwist k).IsElliptic := isElliptic_level56MinimalTwist k
  have _ : Finite (AddCommGroup.torsion (level56QCurveTwist (1 + 4 * k)).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  have hcard_eq : Nat.card (AddCommGroup.torsion (level56QCurveTwist (1 + 4 * k)).toAffine.Point) =
      Nat.card (AddCommGroup.torsion (level56MinimalTwist k).toAffine.Point) := by
    rw [← card_torsion_variableChange (level56QCurveTwist (1 + 4 * k)) level56MinimalChange,
      level56MinimalChange_twist k]
  obtain ⟨hprimes_min, hnot9_min⟩ :=
    odd_torsion_dvd_three_of_dyadic_good_model (level56MinimalTwist k)
      (dyadic_good_hypotheses_level56MinimalTwist k)
  refine eq_two_or_six_of_two_three_bounds Nat.card_pos
    (fun p hp hd ↦ hprimes_min p hp (hcard_eq ▸ hd))
    (not_four_dvd_card_torsion_level56QCurveTwist hk)
    (fun h9 ↦ hnot9_min (hcard_eq ▸ h9))

theorem card_torsion_level56QCurveConjTwist_dvd_six (k : ℤ) :
    Nat.card (AddCommGroup.torsion (level56QCurveConjTwist (1 + 4 * k)).toAffine.Point) ∣ 6 := by
  have hk : (1 + 4 * k : ℤ) ≠ 0 := by omega
  let _ : (level56QCurveConjTwist (1 + 4 * k)).IsElliptic := isElliptic_level56QCurveConjTwist hk
  let _ : (level56MinimalConjTwist k).IsElliptic := isElliptic_level56MinimalConjTwist k
  have _ : Finite (AddCommGroup.torsion (level56QCurveConjTwist (1 + 4 * k)).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  have hcard_eq :
      Nat.card (AddCommGroup.torsion (level56QCurveConjTwist (1 + 4 * k)).toAffine.Point) =
      Nat.card (AddCommGroup.torsion (level56MinimalConjTwist k).toAffine.Point) := by
    rw [← card_torsion_variableChange (level56QCurveConjTwist (1 + 4 * k)) level56MinimalConjChange,
      level56MinimalConjChange_twist k]
  obtain ⟨hprimes_min, hnot9_min⟩ :=
    odd_torsion_dvd_three_of_dyadic_good_model (level56MinimalConjTwist k)
      (dyadic_good_hypotheses_level56MinimalConjTwist k)
  refine eq_two_or_six_of_two_three_bounds Nat.card_pos
    (fun p hp hd ↦ hprimes_min p hp (hcard_eq ▸ hd))
    (not_four_dvd_card_torsion_level56QCurveConjTwist hk)
    (fun h9 ↦ hnot9_min (hcard_eq ▸ h9))

/-- **Exact Torsion Order `#W_{56}(ℚ(√2))_tors = 6`** on the untwisted base `ℚ`-curve `W_{56}`. -/
theorem card_torsion_level56QCurve :
    Nat.card (AddCommGroup.torsion level56QCurve.toAffine.Point) = 6 := by
  have heq : level56QCurveTwist (1 + 4 * 0) = level56QCurve := by
    ext <;> simp [level56QCurveTwist, level56QCurve, twoIsogenyCurve]
  have hdvd6 : Nat.card (AddCommGroup.torsion level56QCurve.toAffine.Point) ∣ 6 := by
    have h := card_torsion_level56QCurveTwist_dvd_six 0
    rwa [heq] at h
  exact Nat.dvd_antisymm hdvd6 six_dvd_card_torsion_level56QCurve

/-- **Exact Torsion Order `#σ(W_{56})(ℚ(√2))_tors = 6`** on the conjugate base `ℚ`-curve `σ(W_{56})`. -/
theorem card_torsion_level56QCurveConj :
    Nat.card (AddCommGroup.torsion level56QCurveConj.toAffine.Point) = 6 := by
  have heq : level56QCurveConjTwist (1 + 4 * 0) = level56QCurveConj := by
    ext <;> simp [level56QCurveConjTwist, level56QCurveConj, twoIsogenyCurve]
  have hdvd6 : Nat.card (AddCommGroup.torsion level56QCurveConj.toAffine.Point) ∣ 6 := by
    have h := card_torsion_level56QCurveConjTwist_dvd_six 0
    rwa [heq] at h
  exact Nat.dvd_antisymm hdvd6 six_dvd_card_torsion_level56QCurveConj

private theorem two_dvd_card_torsion_level56QCurveTwist {d : ℤ} (hd : d ≠ 0) :
    2 ∣ Nat.card (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) := by
  unfold level56QCurveTwist
  have hb := level56Twist_b_ne_zero hd
  have hdisc := level56Twist_disc_ne_zero hd
  let E := twoIsogenyCurve realQuadTwoField ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have _ : Finite (AddCommGroup.torsion E.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  let z0 : E.toAffine.Point :=
    twoIsogenyOrigin (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have hz0_2 : (2 : ℕ) • z0 = 0 := by
    dsimp [z0]; rw [two_nsmul, twoIsogenyOrigin_add_self (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc]
  have hz0_T : z0 ∈ AddCommGroup.torsion E.toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, hz0_2⟩
  let t0 : AddCommGroup.torsion E.toAffine.Point := ⟨z0, hz0_T⟩
  have hord : addOrderOf t0 = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine addOrderOf_eq_prime (Subtype.ext hz0_2) ?_
    intro h0
    have hz : z0 = 0 := congrArg Subtype.val h0
    dsimp [z0, twoIsogenyOrigin] at hz
    nomatch hz
  have hdvd := addOrderOf_dvd_natCard t0
  rwa [hord] at hdvd

private theorem two_dvd_card_torsion_level56QCurveConjTwist {d : ℤ} (hd : d ≠ 0) :
    2 ∣ Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) := by
  unfold level56QCurveConjTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero
  have hdisc : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) ≠ 0 := by
    have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_disc_factor_ne_zero
  let E := twoIsogenyCurve realQuadTwoField (-((d : realQuadTwoField) * (4 * sqrtTwo)))
    ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have _ : Finite (AddCommGroup.torsion E.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  let z0 : E.toAffine.Point :=
    twoIsogenyOrigin (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have hz0_2 : (2 : ℕ) • z0 = 0 := by
    dsimp [z0]; rw [two_nsmul, twoIsogenyOrigin_add_self (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc]
  have hz0_T : z0 ∈ AddCommGroup.torsion E.toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, hz0_2⟩
  let t0 : AddCommGroup.torsion E.toAffine.Point := ⟨z0, hz0_T⟩
  have hord : addOrderOf t0 = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine addOrderOf_eq_prime (Subtype.ext hz0_2) ?_
    intro h0
    have hz : z0 = 0 := congrArg Subtype.val h0
    dsimp [z0, twoIsogenyOrigin] at hz
    nomatch hz
  have hdvd := addOrderOf_dvd_natCard t0
  rwa [hord] at hdvd

/-- **Uniform Exact Torsion Order `#W_{56}^{(d_q)}(ℚ(√2))_tors = 2` Across All Odd Primes `q`
(Including Every `q ∈ admissibleLevel56Primes` and Specifically `q = 3`)**. -/
theorem card_torsion_level56QCurveTwist_signedPrimeDisc {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.card (AddCommGroup.torsion
      (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) = 2 := by
  have hd : signedPrimeDisc q ≠ 0 := signedPrimeDisc_ne_zero hq.ne_zero
  obtain ⟨k, hk⟩ := signedPrimeDisc_eq_one_add_four_mul hq hq2
  have hdvd6 : Nat.card (AddCommGroup.torsion
      (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) ∣ 6 := by
    rw [hk]; exact card_torsion_level56QCurveTwist_dvd_six k
  have h2 : 2 ∣ Nat.card (AddCommGroup.torsion
      (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) :=
    two_dvd_card_torsion_level56QCurveTwist hd
  have hnot3 : ¬ 3 ∣ Nat.card (AddCommGroup.torsion
      (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) :=
    not_three_dvd_card_torsion_level56QCurveTwist_of_not_isSquare hd
      (not_isSquare_signedPrimeDisc_realQuadTwoField hq hq2)
  set N := Nat.card (AddCommGroup.torsion
    (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point)
  have hle6 : N ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
  interval_cases N <;> omega

/-- **Uniform Exact Torsion Order `#σ(W_{56}^{(d_q)})(ℚ(√2))_tors = 2` Across All Odd Primes `q`
(Including Every `q ∈ admissibleLevel56Primes` and Specifically `q = 3`)**. -/
theorem card_torsion_level56QCurveConjTwist_signedPrimeDisc {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.card (AddCommGroup.torsion
      (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) = 2 := by
  have hd : signedPrimeDisc q ≠ 0 := signedPrimeDisc_ne_zero hq.ne_zero
  obtain ⟨k, hk⟩ := signedPrimeDisc_eq_one_add_four_mul hq hq2
  have hdvd6 : Nat.card (AddCommGroup.torsion
      (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) ∣ 6 := by
    rw [hk]; exact card_torsion_level56QCurveConjTwist_dvd_six k
  have h2 : 2 ∣ Nat.card (AddCommGroup.torsion
      (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) :=
    two_dvd_card_torsion_level56QCurveConjTwist hd
  have hnot3 : ¬ 3 ∣ Nat.card (AddCommGroup.torsion
      (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) :=
    not_three_dvd_card_torsion_level56QCurveConjTwist_of_not_isSquare hd
      (not_isSquare_signedPrimeDisc_realQuadTwoField hq hq2)
  set N := Nat.card (AddCommGroup.torsion
    (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point)
  have hle6 : N ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
  interval_cases N <;> omega

theorem card_torsion_level56QCurveTwist_admissible {q : ℕ} (hq : q ∈ admissibleLevel56Primes) :
    Nat.card (AddCommGroup.torsion
      (level56QCurveTwist (signedPrimeDisc q)).toAffine.Point) = 2 ∧
    Nat.card (AddCommGroup.torsion
      (level56QCurveConjTwist (signedPrimeDisc q)).toAffine.Point) = 2 := by
  have hq2 : q ≠ 2 := by
    rcases hq with ⟨_, h8, _⟩
    omega
  exact ⟨card_torsion_level56QCurveTwist_signedPrimeDisc hq.1 hq2,
    card_torsion_level56QCurveConjTwist_signedPrimeDisc hq.1 hq2⟩

end TruthMines.Results.IntrinsicQCurveStrongBsd
end
