module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import Mathlib.Tactic.ComputeDegree
public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs

/-!
# Canonical Definitions for `TruthMines.Results.NumberFieldBsdRegulatorAndPeriods`

Defines `weierstrassFourCubic`, `complexWeierstrassPeriod`, `complexPeriod`, and the
`ℚ(√-5)` Cremona `37a1` rank-`2` witness.
-/

@[expose] public section
noncomputable section

open Polynomial MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Results.MultiplicativeBsdRegulator

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

/-- Completed-square Weierstrass polynomial `4 x³ + b₂ x² + 2 b₄ x + b₆ = (2 y + a₁ x + a₃)²`
on a Weierstrass curve `W : WeierstrassCurve R`. -/
def weierstrassFourCubic {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Complex-place 2-dimensional covolume period `Ω_ℂ(E) = ∫_{E(ℂ)} |ω_E ∧ ω̄_E|` for a complex
Weierstrass curve `E : WeierstrassCurve ℂ`, expressed via the 2-to-1 `x`-coordinate projection
onto `ℂ` with `|dx ∧ dx̄| = 2 d(Re x) d(Im x)`. Note on normalization: T. Dokchitser &
V. Dokchitser (*Ann. of Math.* **172** (2010), Conjecture 2.1; *Doc. Math.* **18** (2013),
Definition 7.2) include an additional factor of `2` at each complex place (defining the local
complex-place period as `2 ∫_{E(ℂ)} |ω_E ∧ ω̄_E| = 2 * complexWeierstrassPeriod E`), giving a
`2 ^ r₂(K)` conversion factor across the `r₂(K)` complex places of a number field `K`. -/
def complexWeierstrassPeriod (E : WeierstrassCurve ℂ) : ℝ :=
  ∫ z : ℂ, 4 / ‖weierstrassFourCubic E z‖

/-- Complex 2-dimensional covolume period `Ω_ℂ(W) = ∫_{W(ℂ)} |ω_W ∧ ω̄_W|` of a rational
Weierstrass curve `W : WeierstrassCurve ℚ` (`= (1 / 2)` times the Dokchitser–Dokchitser
complex-place period convention). -/
def complexPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  complexWeierstrassPeriod (W.map (algebraMap ℚ ℂ))

/-- Defining polynomial `X² + 5 ∈ ℚ[X]` for the imaginary quadratic field `ℚ(√-5)`
(signature `(r₁, r₂) = (0, 1)`). -/
def imagQuadPoly : ℚ[X] :=
  X ^ 2 + C 5

/-- The imaginary quadratic number field `ℚ(√-5) = AdjoinRoot (X² + 5 : ℚ[X])`. -/
abbrev ImagQuadQSqrtNeg5 : Type :=
  AdjoinRoot imagQuadPoly

theorem imagQuadPoly_natDegree : imagQuadPoly.natDegree = 2 := by
  dsimp [imagQuadPoly]
  compute_degree!

theorem imagQuadPoly_irreducible : Irreducible imagQuadPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [imagQuadPoly_natDegree]; decide) ?_
  intro q hroot
  simp only [imagQuadPoly, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  nlinarith [sq_nonneg q]

instance imagQuadPoly_fact_irreducible : Fact (Irreducible imagQuadPoly) :=
  ⟨imagQuadPoly_irreducible⟩

theorem imagQuadRoot_sq :
    (AdjoinRoot.root imagQuadPoly : ImagQuadQSqrtNeg5) ^ 2 = -5 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ ImagQuadQSqrtNeg5)
      (AdjoinRoot.root imagQuadPoly) (X ^ 2 + C 5) = 0 :=
    AdjoinRoot.eval₂_root imagQuadPoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat] at h0
  linear_combination h0

/-- The `ℚ`-rational generator `P₁ = (0, 0)` base-changed to `curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPt1 : (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  Point.some 0 0 (((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]))

/-- Heegner-type imaginary-quadratic generator
`P₂ = (3 / 4, -1 / 2 + √-5 / 8) ∈ curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPt2 : (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  Point.some (3 / 4) (-1 / 2 + (1 / 8) * AdjoinRoot.root imagQuadPoly)
    (((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_one, map_neg]
      linear_combination (1 / 64 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq))

/-- Explicit rank-`2` tuple `![(0, 0), (3 / 4, -1 / 2 + √-5 / 8)]` on `curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPair :
    Fin 2 → (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  ![cremona37a1ImagQuadPt1, cremona37a1ImagQuadPt2]

instance shortCharZero_isElliptic_of_rat (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {F : Type*} [Field F] [CharZero F] :
    (shortWeierstrassCurve (A : F) (B : F)).IsElliptic := by
  have heq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (Rat.castHom F) =
      shortWeierstrassCurve (A : F) (B : F) := by
    ext <;> simp [shortWeierstrassCurve]
  rw [← heq]
  infer_instance

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
end
