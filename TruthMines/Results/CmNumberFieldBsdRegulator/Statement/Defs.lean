module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import Mathlib.Tactic.ComputeDegree
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange

/-!
# Canonical Definitions for `TruthMines.Results.CmNumberFieldBsdRegulator`

Defines `cmShortCond`, the `ℚ(i)` rank-`2` CM witness on `y² = x³ - 2 x`, and the intrinsic
non-rational `j = 0` sextic twist witness `y² = x³ + (θ + 16 θ²)` over `ℚ(∛2)`.
-/

@[expose] public section
noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.CmNumberFieldBsdRegulator

/-- Short Weierstrass coefficient condition (`A = 0` for `j = 0`, `B = 0` for `j = 1728`). -/
def cmShortCond (isJ0 : Bool) (A B : ℤ) : Prop :=
  if isJ0 then A = 0 else B = 0

/-- Defining polynomial `X² + 1 ∈ ℚ[X]` for the Gaussian field `ℚ(i)`. -/
def gaussPoly : ℚ[X] :=
  Polynomial.X ^ 2 + Polynomial.C 1

/-- The Gaussian field `ℚ(i) = AdjoinRoot (X² + 1 : ℚ[X])`. -/
abbrev GaussFieldQI : Type :=
  AdjoinRoot gaussPoly

theorem gaussPoly_natDegree : gaussPoly.natDegree = 2 := by
  dsimp [gaussPoly]
  compute_degree!

theorem gaussPoly_irreducible : Irreducible gaussPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [gaussPoly_natDegree]; decide) ?_
  intro q hroot
  simp only [gaussPoly, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  nlinarith [sq_nonneg q]

instance gaussPoly_fact_irreducible : Fact (Irreducible gaussPoly) :=
  ⟨gaussPoly_irreducible⟩

theorem gaussRoot_sq :
    (AdjoinRoot.root gaussPoly : GaussFieldQI) ^ 2 = -1 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ GaussFieldQI)
      (AdjoinRoot.root gaussPoly) (Polynomial.X ^ 2 + Polynomial.C 1) = 0 :=
    AdjoinRoot.eval₂_root gaussPoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_one] at h0
  linear_combination h0

/-- The CM elliptic curve `E₁₇₂₈ : y² = x³ - 2 x` over `ℚ` (`j = 1728`, good or additive reduction
at all primes). -/
def curve1728Neg2 : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((-2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

instance curve1728Neg2_isElliptic : curve1728Neg2.IsElliptic := by
  constructor
  norm_num [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Base-changed generator `P₁ = (2, 2)` on `curve1728Neg2(ℚ(i))`. -/
def gaussCmPt1 : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  Point.some 2 2 (((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]))

/-- CM image `P₂ = [i] P₁ = (-2, 2 i)` on `curve1728Neg2(ℚ(i))` (`ℤ[i]`-dependent with `P₁`,
`ℤ`-linearly independent). -/
def gaussCmPt2 : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  Point.some (-2) (2 * AdjoinRoot.root gaussPoly)
    (((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_neg, map_ofNat]
      linear_combination (4 : GaussFieldQI) * gaussRoot_sq))

/-- `ℤ[i]`-dependent, `ℤ`-linearly independent rank-`2` tuple `![(2, 2), (-2, 2 i)]` on
`curve1728Neg2(ℚ(i))`. -/
def gaussCmRank2Pair :
    Fin 2 → (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  ![gaussCmPt1, gaussCmPt2]

/-- Defining polynomial `X³ - 2 ∈ ℚ[X]` for the non-Galois mixed-signature cubic field `ℚ(∛2)`. -/
def cubicPoly2 : ℚ[X] :=
  Polynomial.X ^ 3 - Polynomial.C 2

/-- The non-Galois cubic number field `ℚ(∛2) = AdjoinRoot (X³ - 2 : ℚ[X])`
(signature `(r₁, r₂) = (1, 1)`). -/
abbrev CubicFieldQCbrt2 : Type :=
  AdjoinRoot cubicPoly2

theorem cubicPoly2_natDegree : cubicPoly2.natDegree = 3 := by
  dsimp [cubicPoly2]
  compute_degree!

theorem rat_cube_ne_two_mul_odd_sq {n : ℤ} (hn_odd : Odd n) (q : ℚ) (e : Bool) :
    q ^ 3 ≠ (if e then 4 else 2) * (n : ℚ) ^ 2 := by
  intro hq
  obtain ⟨u, hu⟩ := hn_odd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hfrac : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
  have hcross_q : (q.num : ℚ) ^ 3 =
      ((if e then (4 : ℤ) else 2) : ℚ) * (n : ℚ) ^ 2 * (q.den : ℚ) ^ 3 := by
    have h1 := hq
    rw [← hfrac, div_pow] at h1
    have h2 := (div_eq_iff (pow_ne_zero 3 hden_ne)).mp h1
    cases e <;> (dsimp at h2 ⊢; linear_combination h2)
  have hcross : q.num ^ 3 = (if e then 4 else 2) * n ^ 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hcross_q
  have hnum_even : ∃ k : ℤ, q.num = 2 * k := by
    rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rw [hk] at hcross
      have hlhs : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
      have hrhs : ∃ t : ℤ, (if e then (4 : ℤ) else 2) * n ^ 2 * (q.den : ℤ) ^ 3 = 2 * t := by
        cases e
        · exact ⟨n ^ 2 * (q.den : ℤ) ^ 3, by dsimp; ring⟩
        · exact ⟨2 * n ^ 2 * (q.den : ℤ) ^ 3, by dsimp; ring⟩
      obtain ⟨t, ht⟩ := hrhs
      rw [hlhs, ht] at hcross
      omega
  obtain ⟨k, hk⟩ := hnum_even
  rw [hk] at hcross
  have hden_even : ∃ m : ℕ, q.den = 2 * m := by
    rcases Nat.even_or_odd q.den with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, by omega⟩
    · exfalso
      cases e
      · dsimp at hcross
        have hred : 4 * k ^ 3 = (2 * u + 1) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ 3 := by
          rw [hu, hm] at hcross; linarith
        push_cast at hred
        have hrhs : (2 * u + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 3 =
            2 * ((2 * u ^ 2 + 2 * u) * (2 * (m : ℤ) + 1) ^ 3 +
              4 * (m : ℤ) ^ 3 + 6 * (m : ℤ) ^ 2 + 3 * (m : ℤ)) + 1 := by ring
        rw [hrhs] at hred; omega
      · dsimp at hcross
        have hred : 2 * k ^ 3 = (2 * u + 1) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ 3 := by
          rw [hu, hm] at hcross; linarith
        push_cast at hred
        have hrhs : (2 * u + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 3 =
            2 * ((2 * u ^ 2 + 2 * u) * (2 * (m : ℤ) + 1) ^ 3 +
              4 * (m : ℤ) ^ 3 + 6 * (m : ℤ) ^ 2 + 3 * (m : ℤ)) + 1 := by ring
        rw [hrhs] at hred; omega
  obtain ⟨m, hm⟩ := hden_even
  have h2_num : 2 ∣ q.num.natAbs := ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩
  have h2_den : 2 ∣ q.den := ⟨m, hm⟩
  have h2_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_num h2_den
  rw [q.reduced] at h2_gcd
  omega

theorem cubicPoly2_irreducible : Irreducible cubicPoly2 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [cubicPoly2_natDegree]; decide) ?_
  intro q hroot
  simp only [cubicPoly2, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hq3 : q ^ 3 = (if false then 4 else 2) * ((1 : ℤ) : ℚ) ^ 2 := by
    dsimp; norm_num; linear_combination hroot
  exact rat_cube_ne_two_mul_odd_sq ⟨0, by ring⟩ q false hq3

instance cubicPoly2_fact_irreducible : Fact (Irreducible cubicPoly2) :=
  ⟨cubicPoly2_irreducible⟩

theorem cubicRoot_cube :
    (AdjoinRoot.root cubicPoly2 : CubicFieldQCbrt2) ^ 3 = 2 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ CubicFieldQCbrt2)
      (AdjoinRoot.root cubicPoly2) (Polynomial.X ^ 3 - Polynomial.C 2) = 0 :=
    AdjoinRoot.eval₂_root cubicPoly2
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat] at h0
  linear_combination h0


/-- Intrinsic `j = 0` sextic-twist parameter `B_K = θ + 16 θ² ∈ ℚ(∛2)`. -/
def cubicSexticParam : CubicFieldQCbrt2 :=
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  θ + 16 * θ ^ 2

theorem cubicSexticFactor_mul_inv :
    let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
    (1 + 16 * θ) * (1 - 16 * θ + 256 * θ ^ 2) = 8193 := by
  intro θ
  linear_combination (4096 : CubicFieldQCbrt2) * cubicRoot_cube

theorem cubicSexticParam_ne_zero : cubicSexticParam ≠ 0 := by
  intro h0
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  have hθ_ne : θ ≠ 0 := by
    intro hθ0
    have hc := cubicRoot_cube
    change θ ^ 3 = 2 at hc
    rw [hθ0] at hc; norm_num at hc
  have hfac_ne : 1 + 16 * θ ≠ 0 := by
    intro hf0
    have hm := cubicSexticFactor_mul_inv
    change (1 + 16 * θ) * (1 - 16 * θ + 256 * θ ^ 2) = 8193 at hm
    rw [hf0, zero_mul] at hm; norm_num at hm
  have hprod : θ * (1 + 16 * θ) = cubicSexticParam := by
    dsimp [cubicSexticParam, θ]; ring
  exact mul_ne_zero hθ_ne hfac_ne (hprod.trans h0)

/-- Intrinsic `j = 0` sextic twist `E_sextic : y² = x³ + (θ + 16 θ²)` over `K = ℚ(∛2)`. -/
def cubicSexticTwistCurve : WeierstrassCurve CubicFieldQCbrt2 :=
  shortWeierstrassCurve 0 cubicSexticParam

instance cubicSexticTwistCurve_isElliptic : cubicSexticTwistCurve.IsElliptic := by
  constructor
  have hΔ : cubicSexticTwistCurve.Δ = -432 * cubicSexticParam ^ 2 := by
    dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine (Units.mk0 cubicSexticTwistCurve.Δ ?_).isUnit
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 cubicSexticParam_ne_zero)

/-- Explicit `ℚ(∛2)`-rational point `P_K = (1 / 4, (1 + 32 θ) / 8)` on `cubicSexticTwistCurve`. -/
def cubicSexticTwistPoint : cubicSexticTwistCurve.toAffine.Point :=
  Point.some (1 / 4) ((1 + 32 * AdjoinRoot.root cubicPoly2) / 8)
    ((cubicSexticTwistCurve.toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, cubicSexticParam]
      ring))

end TruthMines.Results.CmNumberFieldBsdRegulator
end
