-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.
Adapted from `projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/`
in `https://github.com/AndrewVSutherland/alpoge-anon-claude`
(Copyright 2026 Levent Alpöge; Copyright 2026 Andrew V. Sutherland),
licensed under the Apache License, Version 2.0.

# Homogeneous Doubling Polynomials, Height Comparison, and Arakelov Evaluation Determinants

This internal engine module establishes the archimedean and `p`-adic doubling-polynomial and
Arakelov determinant estimates on integral short Weierstrass elliptic curves
`shortWeierstrass A B` (`y² = x³ + A x + B`, `4 A³ + 27 B² ≠ 0`) used by
`CanonicalHeightLowerBound.lean` and `UniformWeierstrassPoints.lean`:

1. **Curve-Uniform Canonical vs. Naive Height Comparison**
   (`shortWeierstrass_canonicalHeight_sub_naiveHeight_le`):
   Bounds `|ellipticCanonicalHeight (shortWeierstrass A B) P - P.naiveHeight| ≤ C * logCurveHeight A B`
   with an absolute constant `C > 0` independent of `A, B, P`, via homogeneous resultant elimination
   on the degree-`4` projective `x`-coordinate doubling map `doublingXMap`.
2. **Arakelov Evaluation Determinant Inequality at Singular Mod-`p` Fibres**
   (`shortWeierstrass_arakelov_bad_prime_bound`):
   Proves linear independence and non-vanishing of the `4^j × 4^j` homogeneous evaluation matrix
   built from iterates of `doublingXMap`, combines `p`-adic Taylor-ideal divisibility of order
   `4^(j - 1) * (4^(j - 1) - 1) / 2` at primes `p ≥ 5` of bad reduction avoided by the points'
   `2`-power orbits with archimedean Hadamard bounds, and passes to the Néron–Tate canonical height
   limit.
-/


module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import TruthMines.Results.PlaneCubicCampana.WeierstrassFibre.HalvingFieldRankBound

@[expose] public section

noncomputable section

open Real Filter Topology Height MvPolynomial Finset WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory

set_option linter.style.haveILetI false

namespace TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

/-- Logarithmic height `log max(|A|³, B², 2) ≥ log 2` of an integral short Weierstrass model
`y² = x³ + A x + B`. -/
def logCurveHeight (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

/-- Homogeneous degree-`4` projective `x`-coordinate doubling map on `y² = x³ + A x + B`. -/
def doublingXMap {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

/-- Predicate characterizing points `P ∈ E(ℚ)` reducing to the singular point modulo a prime `p`. -/
def HasSingularModPReduction {A B : ℤ} (p : ℕ) :
    (shortWeierstrass A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ =>
      0 ≤ padicValRat p x ∧
        (y = 0 ∨ 0 < padicValRat p y) ∧
        (3 * x ^ 2 + A = 0 ∨ 0 < padicValRat p (3 * x ^ 2 + A))

private abbrev ShortPt (A B : ℤ) : Type :=
  (shortWeierstrass A B).toAffine.Point

private def IsPadicIntegralRat (p : ℕ) (q : ℚ) : Prop :=
  0 ≤ padicValRat p q

private def IsPadicPosValRat (p : ℕ) (q : ℚ) : Prop :=
  q = 0 ∨ 0 < padicValRat p q

private def canonicalHeightLim {A B : ℤ} (P : ShortPt A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

private lemma canonicalHeightLim_tendsto_and_eq {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0)
    (P : ShortPt A B) :
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)
      atTop (𝓝 (ellipticCanonicalHeight (shortWeierstrass A B) P)) ∧
    canonicalHeightLim P = ellipticCanonicalHeight (shortWeierstrass A B) P := by
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law (shortWeierstrass A B).toAffine
  have h0 : (0 : ShortPt A B).naiveHeight = 0 := by
    simp [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
  have ht0 := SingleFold.QuadraticLimit.tendsto_sequence
    WeierstrassCurve.Affine.Point.naiveHeight C h0 hC P
  have hfun : (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) =
      SingleFold.QuadraticLimit.sequence WeierstrassCurve.Affine.Point.naiveHeight P := by
    funext m
    simp [SingleFold.QuadraticLimit.sequence, div_eq_inv_mul, inv_pow]
  have ht : Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)
      atTop (𝓝 (ellipticCanonicalHeight (shortWeierstrass A B) P)) := by
    rw [hfun]
    exact ht0
  exact ⟨ht, ht.limUnder_eq⟩

private def TendstoCanonicalHeightLimProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonicalHeightLim P))

private lemma tendstoCanonicalHeightLim_holds : TendstoCanonicalHeightLimProp := by
  intro A B hΔ P
  obtain ⟨ht, heq⟩ := canonicalHeightLim_tendsto_and_eq hΔ P
  rwa [heq]

theorem shortWeierstrass_canonicalHeight_zsmul {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0)
    (P : (shortWeierstrass A B).toAffine.Point) (n : ℤ) :
    ellipticCanonicalHeight (shortWeierstrass A B) (n • P) =
      (n : ℝ) ^ 2 * ellipticCanonicalHeight (shortWeierstrass A B) P := by
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  obtain ⟨_, h0, _, hpar, hnsmul⟩ := ellipticCanonicalHeight_properties (shortWeierstrass A B)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, Int.cast_natCast]
    exact hnsmul P k
  · have hneg : ∀ Q : (shortWeierstrass A B).toAffine.Point,
        ellipticCanonicalHeight (shortWeierstrass A B) (-Q) =
          ellipticCanonicalHeight (shortWeierstrass A B) Q := by
      intro Q
      have hk := hpar 0 Q
      rw [zero_add, zero_sub, h0] at hk
      linarith
    rw [neg_smul, hneg, natCast_zsmul, hnsmul P k]
    push_cast
    ring

theorem shortWeierstrass_canonicalHeight_eq_zero_iff {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0)
    (P : (shortWeierstrass A B).toAffine.Point) :
    ellipticCanonicalHeight (shortWeierstrass A B) P = 0 ↔ IsOfFinAddOrder P := by
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  letI : Northcott (ellipticCanonicalHeight (shortWeierstrass A B)) :=
    instNorthcottEllipticCanonicalHeight (shortWeierstrass A B)
  obtain ⟨_, h0, _, _, hnsmul⟩ := ellipticCanonicalHeight_properties (shortWeierstrass A B)
  constructor
  · intro hP
    have hmem : ∀ n : ℕ, n • P ∈ {Q | ellipticCanonicalHeight (shortWeierstrass A B) Q ≤ 0} := by
      intro n
      show ellipticCanonicalHeight (shortWeierstrass A B) (n • P) ≤ 0
      rw [hnsmul P n, hP, mul_zero]
    obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem
      (Northcott.finite_le (h := ellipticCanonicalHeight (shortWeierstrass A B)) 0)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    rw [sub_nsmul _ hab.le, ← he]
    abel
  · intro hP
    obtain ⟨n, hn, hnP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
    have h1 := hnsmul P n
    rw [hnP, h0] at h1
    have hn' : (n : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_left hn'

private def DoublingXRepProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • doublingXMap A B P.xRep

private def DoublingCoprimeGcdProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (doublingXMap A B ![a, b] 0) (doublingXMap A B ![a, b] 1) : ℤ) ∣
      4 * negCubicDiscr A B

private def ArchimedeanDoublingStepProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖doublingXMap A B v‖ - 4 * Real.log ‖v‖| ≤ C * logCurveHeight A B

private def iterDoublingPoly (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => doublingXMap A B (iterDoublingPoly A B i)

private def arakelovBasisPoly (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, iterDoublingPoly A B i 0 ^ (a i : ℕ) * iterDoublingPoly A B i 1 ^ (3 - (a i : ℕ))

private def ArakelovBasisLinIndepProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ
      (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (arakelovBasisPoly A B j a))

private def arakelovEvalMatrix (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (arakelovBasisPoly A B j a)

private def ArakelovDetNeZeroProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (arakelovEvalMatrix A B j v).det ≠ 0

private def LinIndepImpliesDetNeZeroProp : Prop :=
  ArakelovBasisLinIndepProp → ArakelovDetNeZeroProp

private def BadPrimeDetDivisibilityProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (arakelovEvalMatrix A B j v).det

private def NonSingularCoprimeStepProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : ShortPt A B,
    ¬ HasSingularModPReduction p P → ∀ a b : ℤ, IsCoprime a b →
      (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (doublingXMap A B ![a, b] 0) (doublingXMap A B ![a, b] 1) : ℤ)

private def ArchimedeanLogDetUpperProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((arakelovEvalMatrix A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(doublingXMap A B)^[m] (v b)‖ +
          3 * j * C * logCurveHeight A B)

private def ArchimedeanStepToLogDetProp : Prop :=
  ArchimedeanDoublingStepProp → DoublingCoprimeGcdProp → ArchimedeanLogDetUpperProp

private def PadicValDetLowerProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (arakelovEvalMatrix A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((doublingXMap A B)^[m] (v b) 0)
              ((doublingXMap A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * negCubicDiscr A B) : ℝ)) ≤
          (padicValInt p (arakelovEvalMatrix A B j v).det : ℝ)

private def CoprimeGcdToPadicDetProp : Prop :=
  DoublingCoprimeGcdProp → PadicValDetLowerProp

private def ArakelovBadPrimeSumProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortPt A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ HasSingularModPReduction p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonicalHeightLim (P b) + C * 4 ^ j * j * logCurveHeight A B

private def ArakelovSynthesisProp : Prop :=
  TendstoCanonicalHeightLimProp → DoublingXRepProp → DoublingCoprimeGcdProp →
    ArchimedeanLogDetUpperProp → PadicValDetLowerProp → ArakelovDetNeZeroProp →
    BadPrimeDetDivisibilityProp → NonSingularCoprimeStepProp → ArakelovBadPrimeSumProp

private def CanonicalNaiveDiffProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    |canonicalHeightLim P - P.naiveHeight| ≤ C * logCurveHeight A B

private def HeightDiffSynthesisProp : Prop :=
  TendstoCanonicalHeightLimProp → DoublingXRepProp → DoublingCoprimeGcdProp →
    ArchimedeanDoublingStepProp → CanonicalNaiveDiffProp


/-! ## Section 1: Projective `x`-Coordinate Doubling Formula and Resultant Identities -/


private lemma doubling_bezout_univariate (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * doublingXMap A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * doublingXMap A B ![x, 1] 1 =
        4 * (negCubicDiscr A B : ℚ) := by
  simp only [doublingXMap, negCubicDiscr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma doubling_fst_ne_zero_of_snd_eq_zero (A B : ℤ) (hD : negCubicDiscr A B ≠ 0) (x : ℚ)
    (hV : doublingXMap A B ![x, 1] 1 = 0) : doublingXMap A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := doubling_bezout_univariate A B x
  rw [hU, hV] at h
  have : (negCubicDiscr A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma doubling_snd_at_one (A B : ℤ) (x : ℚ) :
    doublingXMap A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [doublingXMap]

private lemma doubling_fst_at_one (A B : ℤ) (x : ℚ) :
    doublingXMap A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [doublingXMap]

private lemma shortWeierstrass_eq_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [shortWeierstrass] at h1
  linear_combination h1

private theorem doublingXRep_holds : DoublingXRepProp := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : ShortPt A B)).xRep = (1 : ℚ) • doublingXMap A B (0 : ShortPt A B).xRep
    rw [nsmul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [doublingXMap]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := shortWeierstrass_eq_of_nonsingular h
    by_cases hn : y = (shortWeierstrass A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, shortWeierstrass] at hn
        linarith
      have hV : doublingXMap A B ![x, 1] 1 = 0 := by
        rw [doubling_snd_at_one, ← hy, hy0]
        ring
      have hU := doubling_fst_ne_zero_of_snd_eq_zero A B hD x hV
      refine ⟨(doublingXMap A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, shortWeierstrass, hy0]
      have hV : doublingXMap A B ![x, 1] 1 ≠ 0 := by
        rw [doubling_snd_at_one, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(doublingXMap A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [doubling_fst_at_one, doubling_snd_at_one]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [shortWeierstrass, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

private lemma doubling_fst_vec (A B a b : ℤ) :
    doublingXMap A B ![a, b] 0 = a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4 := by
  simp [doublingXMap]

private lemma doubling_snd_vec (A B a b : ℤ) :
    doublingXMap A B ![a, b] 1 = 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
  simp [doublingXMap]

private lemma doubling_bezout_snd_pow7 (A B a b : ℤ) :
    (12 * a ^ 2 * b + 16 * A * b ^ 3) * doublingXMap A B ![a, b] 0 +
      (-3 * a ^ 3 + 5 * A * a * b ^ 2 + 27 * B * b ^ 3) * doublingXMap A B ![a, b] 1 =
      4 * negCubicDiscr A B * b ^ 7 := by
  rw [doubling_fst_vec, doubling_snd_vec, negCubicDiscr]
  ring

private lemma doubling_bezout_fst_pow7 (A B a b : ℤ) :
    ((12 * A ^ 3 * B + 96 * B ^ 3) * b ^ 3 + (12 * A ^ 4 + 88 * A * B ^ 2) * a * b ^ 2 -
        4 * A ^ 2 * B * a ^ 2 * b + (16 * A ^ 3 + 108 * B ^ 2) * a ^ 3) * doublingXMap A B ![a, b] 0 +
      (-(3 * A ^ 5 + 24 * A ^ 2 * B ^ 2) * b ^ 3 + (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b + A ^ 2 * B * a ^ 3) * doublingXMap A B ![a, b] 1 =
      4 * negCubicDiscr A B * a ^ 7 := by
  rw [doubling_fst_vec, doubling_snd_vec, negCubicDiscr]
  ring

private theorem doublingCoprimeGcd_holds : DoublingCoprimeGcdProp := by
  intro A B _ a b hab
  have hU : (Int.gcd (doublingXMap A B ![a, b] 0) (doublingXMap A B ![a, b] 1) : ℤ) ∣
      doublingXMap A B ![a, b] 0 := Int.gcd_dvd_left ..
  have hV : (Int.gcd (doublingXMap A B ![a, b] 0) (doublingXMap A B ![a, b] 1) : ℤ) ∣
      doublingXMap A B ![a, b] 1 := Int.gcd_dvd_right ..
  have ha := doubling_bezout_fst_pow7 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hb := doubling_bezout_snd_pow7 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  obtain ⟨u, v, huv⟩ := hab.pow (m := 7) (n := 7)
  have key : 4 * negCubicDiscr A B =
      u * (4 * negCubicDiscr A B * a ^ 7) + v * (4 * negCubicDiscr A B * b ^ 7) := by
    linear_combination (-(4 * negCubicDiscr A B)) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

private theorem monomial_abs_bound {a b x z H M : ℝ} (c : ℝ) (i j k l : ℕ) (hij : i + j ≤ 5)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H) (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |c * a ^ i * b ^ j * x ^ k * z ^ l| ≤ |c| * (H ^ 5 * M ^ (k + l)) := by
  have hab : |a| ^ i * |b| ^ j ≤ H ^ 5 :=
    calc |a| ^ i * |b| ^ j ≤ H ^ i * H ^ j := by gcongr
      _ = H ^ (i + j) := (pow_add H i j).symm
      _ ≤ H ^ 5 := pow_le_pow_right₀ hH hij
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hxz : |x| ^ k * |z| ^ l ≤ M ^ (k + l) := by
    rw [pow_add]
    gcongr
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  calc |c| * |a| ^ i * |b| ^ j * |x| ^ k * |z| ^ l =
        |c| * ((|a| ^ i * |b| ^ j) * (|x| ^ k * |z| ^ l)) := by ring
    _ ≤ |c| * (H ^ 5 * M ^ (k + l)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hab hxz (by positivity) (by positivity)) (abs_nonneg c)

private theorem doubling_fst_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4 =
      1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3 +
      1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4 by ring]
  have h0 : |1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound 1 0 0 4 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2| ≤ 2 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound (-2) 1 0 2 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3| ≤ 8 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound (-8) 0 1 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound 1 2 0 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0)
    ((-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
  have s2 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
    ((-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
  have s3 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
    (1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4)
  linarith

private theorem doubling_snd_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show 4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3) =
      4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3 +
      4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4 by ring]
  have h0 : |4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound 4 0 0 3 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound 4 1 0 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_abs_bound 4 0 1 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1)
    (4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
  have s2 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
    (4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4)
  linarith

private theorem bezout_coeff_z1_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |12 * x ^ 2 * z + 16 * a * z ^ 3| ≤
      28 * (H ^ 5 * M ^ 3) := by
  rw [show 12 * x ^ 2 * z + 16 * a * z ^ 3 =
      12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1 +
      16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3 by ring]
  have h0 : |12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 12 0 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 16 1 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1)
    (16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3)
  linarith

private theorem bezout_coeff_z2_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3| ≤
      35 * (H ^ 5 * M ^ 3) := by
  rw [show 3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3 =
      3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2 +
      (-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3 by ring]
  have h0 : |3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 3 0 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound (-5) 1 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 27 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound (-27) 0 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0)
    ((-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
  have s2 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
    ((-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3)
  linarith

private theorem bezout_coeff_x1_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      336 * (H ^ 5 * M ^ 3) := by
  rw [show 4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3 +
      96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3 by ring]
  have h0 : |16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 16 3 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0| ≤ 108 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 108 0 2 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound (-4) 2 1 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 12 4 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2| ≤ 88 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 88 1 2 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 12 3 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h6Bound : |96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3| ≤ 96 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 96 0 3 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0)
    (108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
  have s2 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
    ((-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
  have s3 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
    (12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
  have s4 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
    (88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
  have hAbsSum5 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
    (12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
  have hAbsSum6 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
    (96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3)
  linarith

private theorem bezout_coeff_x2_abs_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      283 * (H ^ 5 * M ^ 3) := by
  rw [show a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3 +
      (-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3 by ring]
  have h0 : |1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 1 2 1 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 5 4 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1| ≤ 32 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 32 1 2 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2| ≤ 26 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 26 3 1 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2| ≤ 192 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound 192 0 3 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |(-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound (-3) 5 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h6Bound : |(-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3| ≤ 24 * (H ^ 5 * M ^ 3) :=
    (monomial_abs_bound (-24) 2 2 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0)
    (5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
  have s2 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
    (32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
  have s3 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
    (26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
  have s4 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
    (192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
  have hAbsSum5 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
    ((-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
  have hAbsSum6 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
    ((-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3)
  linarith

private theorem doubling_norm_lower_aux {a b x z H M N : ℝ} (hd : 1 ≤ |4 * a ^ 3 + 27 * b ^ 2|)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) (hM : 0 < M) (hmax : M ≤ max |x| |z|)
    (hU : |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤ N)
    (hV : |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ N) :
    M ^ 4 ≤ 619 * (H ^ 5 * N) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hU
  have h0 : 0 ≤ H ^ 5 * M ^ 3 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hH) 5) (pow_pos hM 3).le
  have key : ∀ w f g : ℝ, |f| ≤ 619 * (H ^ 5 * M ^ 3) → |g| ≤ 619 * (H ^ 5 * M ^ 3) →
      (4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7 =
        f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4) +
          g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3))) →
      4 * |w| ^ 7 ≤ 1238 * (H ^ 5 * M ^ 3) * N := by
    intro w f g hf hg hw
    have h1 : 4 * |w| ^ 7 ≤ |4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7| := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := pow_nonneg (abs_nonneg w) 7
      nlinarith
    rw [hw] at h1
    have h2 := abs_add_le (f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4))
      (g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)))
    rw [abs_mul, abs_mul] at h2
    have h3 : |f| * |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
        619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hf hU (abs_nonneg _) (by positivity)
    have h4 : |g| * |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ 619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hg hV (abs_nonneg _) (by positivity)
    linarith
  have hKeyZ := key z (12 * x ^ 2 * z + 16 * a * z ^ 3)
    (-(3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3))
    ((bezout_coeff_z1_abs_bound hH ha hb hx hz).trans (by linarith))
    ((abs_neg _).trans_le ((bezout_coeff_z2_abs_bound hH ha hb hx hz).trans (by linarith)))
    (by ring)
  have hKeyX := key x
    (4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
        4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    (a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
        2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    ((bezout_coeff_x1_abs_bound hH ha hb hx hz).trans (by linarith))
    ((bezout_coeff_x2_abs_bound hH ha hb hx hz).trans (by linarith))
    (by ring)
  have hM7LeSum : M ^ 7 ≤ |x| ^ 7 + |z| ^ 7 := by
    rcases le_total |x| |z| with h | h
    · rw [max_eq_right h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg x) 7
      linarith
    · rw [max_eq_left h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg z) 7
      linarith
  have h7 : M ^ 3 * (4 * M ^ 4) ≤ M ^ 3 * (2476 * (H ^ 5 * N)) := by
    have : 4 * M ^ 7 ≤ 2476 * (H ^ 5 * M ^ 3) * N := by linarith
    calc M ^ 3 * (4 * M ^ 4) = 4 * M ^ 7 := by ring
      _ ≤ 2476 * (H ^ 5 * M ^ 3) * N := this
      _ = M ^ 3 * (2476 * (H ^ 5 * N)) := by ring
  have := le_of_mul_le_mul_left h7 (pow_pos hM 3)
  linarith

private theorem doubling_fst_real_eq (A B : ℤ) (v : Fin 2 → ℝ) :
    doublingXMap A B v 0 = v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4 := rfl

private theorem doubling_snd_real_eq (A B : ℤ) (v : Fin 2 → ℝ) :
    doublingXMap A B v 1 = 4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3) := rfl

private theorem doubling_norm_upper {A B : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (v : Fin 2 → ℝ) : ‖doublingXMap A B v‖ ≤ 12 * (H ^ 5 * ‖v‖ ^ 4) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have h0 : 0 ≤ H := zero_le_one.trans hH
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Real.norm_eq_abs, doubling_fst_real_eq]
    exact doubling_fst_abs_bound hH ha hb hx hz
  · rw [Real.norm_eq_abs, doubling_snd_real_eq]
    exact doubling_snd_abs_bound hH ha hb hx hz

private theorem doubling_norm_lower {A B : ℤ} {H : ℝ} (hD : negCubicDiscr A B ≠ 0) (hH : 1 ≤ H)
    (ha : |(A : ℝ)| ≤ H) (hb : |(B : ℝ)| ≤ H) {v : Fin 2 → ℝ} (hvProp : v ≠ 0) :
    ‖v‖ ^ 4 ≤ 619 * (H ^ 5 * ‖doublingXMap A B v‖) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have hmax : ‖v‖ ≤ max |v 0| |v 1| :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2
      ⟨by rw [Real.norm_eq_abs]; exact le_max_left _ _,
        by rw [Real.norm_eq_abs]; exact le_max_right _ _⟩)
  have hd : 1 ≤ |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| := by
    have h1 : (1 : ℤ) ≤ |negCubicDiscr A B| := Int.one_le_abs hD
    have h2 : ((negCubicDiscr A B : ℤ) : ℝ) = 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
      push_cast [negCubicDiscr]
      ring
    rw [← h2]
    exact_mod_cast h1
  have hU : |v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4| ≤ ‖doublingXMap A B v‖ := by
    rw [← doubling_fst_real_eq]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 0)
  have hV : |4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3)| ≤
      ‖doublingXMap A B v‖ := by
    rw [← doubling_snd_real_eq]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 1)
  exact doubling_norm_lower_aux hd hH ha hb hx hz (norm_pos_iff.2 hvProp) hmax hU hV

private theorem archimedeanDoublingStep_holds : ArchimedeanDoublingStepProp := by
  refine ⟨15, fun A B hD v hvProp => ?_⟩
  have hM : 0 < ‖v‖ := norm_pos_iff.2 hvProp
  have hAbsALeCube : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h
      exact le_self_pow₀ h1 (by norm_num)
  have hAbsBLeSq : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [← sq_abs]
      exact le_self_pow₀ h1 (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (max (|(A : ℝ)| ^ 3) ((B : ℝ) ^ 2)) 2 := ⟨_, rfl⟩
  have hS : logCurveHeight A B = Real.log E := by rw [hE]; rfl
  have hTwoLeE : 2 ≤ E := hE ▸ le_max_right _ _
  have hE0 : 0 < E := by linarith
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = max (max |(A : ℝ)| |(B : ℝ)|) 1 := ⟨_, rfl⟩
  have hH : 1 ≤ H := hHdef ▸ le_max_right _ _
  have ha : |(A : ℝ)| ≤ H := hHdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hb : |(B : ℝ)| ≤ H := hHdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hH_le_E : H ≤ E := by
    rw [hHdef, hE]
    exact max_le (max_le (hAbsALeCube.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (hAbsBLeSq.trans ((le_max_right _ _).trans (le_max_left _ _)))) (by norm_num)
  have hH5LeE5 : H ^ 5 ≤ E ^ 5 := pow_le_pow_left₀ (by linarith) hH_le_E 5
  have hPowTenBound : (1024 : ℝ) ≤ E ^ 10 :=
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ E ^ 10 := pow_le_pow_left₀ (by norm_num) hTwoLeE 10
  have hUpper := doubling_norm_upper hH ha hb v
  have hLower := doubling_norm_lower hD hH ha hb hvProp
  have hNonnegOrNe : 0 ≤ ‖doublingXMap A B v‖ := norm_nonneg _
  have hNormPow4Pos : 0 < ‖v‖ ^ 4 := pow_pos hM 4
  have hE5Pos : 0 < E ^ 5 := pow_pos hE0 5
  have hE15Split : E ^ 15 = E ^ 10 * E ^ 5 := by ring
  have hNormUpper : ‖doublingXMap A B v‖ ≤ E ^ 15 * ‖v‖ ^ 4 := by
    have : 12 * (H ^ 5 * ‖v‖ ^ 4) ≤ E ^ 10 * (E ^ 5 * ‖v‖ ^ 4) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hH5LeE5 hNormPow4Pos.le) (by positivity)
        (by linarith)
    rw [hE15Split, mul_assoc]
    linarith
  have hNormLower : ‖v‖ ^ 4 ≤ E ^ 15 * ‖doublingXMap A B v‖ := by
    have : 619 * (H ^ 5 * ‖doublingXMap A B v‖) ≤ E ^ 10 * (E ^ 5 * ‖doublingXMap A B v‖) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hH5LeE5 hNonnegOrNe) (by positivity)
        (by linarith)
    rw [hE15Split, mul_assoc]
    linarith
  have hNpos : 0 < ‖doublingXMap A B v‖ :=
    pos_of_mul_pos_right (hNormPow4Pos.trans_le hNormLower) (pow_pos hE0 15).le
  have l1 := Real.log_le_log hNpos hNormUpper
  have l2 := Real.log_le_log hNormPow4Pos hNormLower
  rw [Real.log_mul (pow_pos hE0 15).ne' hNormPow4Pos.ne', Real.log_pow, Real.log_pow] at l1
  rw [Real.log_mul (pow_pos hE0 15).ne' hNpos.ne', Real.log_pow, Real.log_pow] at l2
  push_cast at l1 l2
  rw [hS, abs_le]
  constructor <;> linarith


/-! ## Section 2: Homogeneous Doubling Basis Linear Independence and Evaluation Nonsingularity -/


private noncomputable def iterDoublingPolyRat0 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterDoublingPoly A B i 0)

private noncomputable def iterDoublingPolyRat1 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterDoublingPoly A B i 1)

private noncomputable def arakelovBasisPolyRat (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, iterDoublingPolyRat0 A B i ^ (a i : ℕ) * iterDoublingPolyRat1 A B i ^ (3 - (a i : ℕ))

private lemma iterDoublingPolyRat0_zero (A B : ℤ) : iterDoublingPolyRat0 A B 0 = X 0 := by
  simp [iterDoublingPolyRat0, iterDoublingPoly]

private lemma iterDoublingPolyRat1_zero (A B : ℤ) : iterDoublingPolyRat1 A B 0 = X 1 := by
  simp [iterDoublingPolyRat1, iterDoublingPoly]

private lemma iterDoublingPolyRat0_succ (A B : ℤ) (i : ℕ) :
    iterDoublingPolyRat0 A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 4 * iterDoublingPolyRat1 A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 2 * iterDoublingPolyRat1 A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 1 * iterDoublingPolyRat1 A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 0 * iterDoublingPolyRat1 A B i ^ 4) := by
  simp only [iterDoublingPolyRat0, iterDoublingPolyRat1, iterDoublingPoly, doublingXMap]
  simp
  ring

private lemma iterDoublingPolyRat1_succ (A B : ℤ) (i : ℕ) :
    iterDoublingPolyRat1 A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 3 * iterDoublingPolyRat1 A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 1 * iterDoublingPolyRat1 A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterDoublingPolyRat0 A B i ^ 0 * iterDoublingPolyRat1 A B i ^ 4) := by
  simp only [iterDoublingPolyRat0, iterDoublingPolyRat1, iterDoublingPoly, doublingXMap]
  simp
  ring

private lemma intCast_isHomogeneous_zero_rat (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma term_isHomogeneous_four_mul {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (hvProp : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (hklSum : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (intCast_isHomogeneous_zero_rat c).mul ((hu.pow k).mul (hvProp.pow l))
  convert h using 1
  rw [← hklSum]
  ring

private lemma iterDoublingPolyRat_isHomogeneous (A B : ℤ) (i : ℕ) :
    (iterDoublingPolyRat0 A B i).IsHomogeneous (4 ^ i) ∧ (iterDoublingPolyRat1 A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [iterDoublingPolyRat0_zero, iterDoublingPolyRat1_zero, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, hvProp⟩ := ih
    rw [iterDoublingPolyRat0_succ, iterDoublingPolyRat1_succ, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((term_isHomogeneous_four_mul hu hvProp _ (k := 4) (l := 0) rfl).add
        (term_isHomogeneous_four_mul hu hvProp _ (k := 2) (l := 2) rfl)).add
        (term_isHomogeneous_four_mul hu hvProp _ (k := 1) (l := 3) rfl)).add
        (term_isHomogeneous_four_mul hu hvProp _ (k := 0) (l := 4) rfl)
    · exact ((term_isHomogeneous_four_mul hu hvProp _ (k := 3) (l := 1) rfl).add
        (term_isHomogeneous_four_mul hu hvProp _ (k := 1) (l := 3) rfl)).add
        (term_isHomogeneous_four_mul hu hvProp _ (k := 0) (l := 4) rfl)

private lemma isUnit_four_mul_negCubicDiscr_mvPoly {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) :
    IsUnit ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma iterDoublingPolyRat_isRelPrime {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (i : ℕ) :
    IsRelPrime (iterDoublingPolyRat0 A B i) (iterDoublingPolyRat1 A B i) := by
  induction i with
  | zero =>
    rw [iterDoublingPolyRat0_zero, iterDoublingPolyRat1_zero]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := iterDoublingPolyRat0 A B i
    set v := iterDoublingPolyRat1 A B i
    have hBezoutV7 : ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * iterDoublingPolyRat0 A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * iterDoublingPolyRat1 A B (i + 1) := by
      rw [iterDoublingPolyRat0_succ, iterDoublingPolyRat1_succ, negCubicDiscr]
      push_cast
      ring
    have hBezoutU7 : ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * iterDoublingPolyRat0 A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * iterDoublingPolyRat1 A B (i + 1) := by
      rw [iterDoublingPolyRat0_succ, iterDoublingPolyRat1_succ, negCubicDiscr]
      push_cast
      ring
    have hdDvdV7 : d ∣ v ^ 7 := (isUnit_four_mul_negCubicDiscr_mvPoly hΔ).dvd_mul_left.mp
      (hBezoutV7 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (isUnit_four_mul_negCubicDiscr_mvPoly hΔ).dvd_mul_left.mp
      (hBezoutU7 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact ih.pow (m := 7) (n := 7) hdu hdDvdV7

private lemma iterDoublingPolyRat1_ne_zero {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (i : ℕ) :
    iterDoublingPolyRat1 A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (iterDoublingPolyRat0 A B i) :=
    iterDoublingPolyRat_isRelPrime hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (iterDoublingPolyRat_isHomogeneous A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma homog_factor_eq_zero_of_dvd {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ}
    (huv : IsRelPrime u v) (hvProp : v.IsHomogeneous d) (hvNeZero : v ≠ 0) (ha : a.IsHomogeneous m)
    (hm : m < d) (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have h1 : v ∣ a := (huv.symm.pow_right (n := k)).dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [hvProp.totalDegree hvNeZero, ha.totalDegree ha0] at hle
  omega

private lemma cubic_comb_coeffs_eq_zero {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (hvProp : v.IsHomogeneous d) (hvNeZero : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := homog_factor_eq_zero_of_dvd (k := 3) huv hvProp hvNeZero (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left hvNeZero
  have h2 : a 2 = 0 := homog_factor_eq_zero_of_dvd (k := 2) huv hvProp hvNeZero (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left hvNeZero
  have h1 : a 1 = 0 := homog_factor_eq_zero_of_dvd (k := 1) huv hvProp hvNeZero (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left hvNeZero
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma arakelovBasisPolyRat_succ (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    arakelovBasisPolyRat A B (j + 1) a = arakelovBasisPolyRat A B j (Fin.init a) *
      (iterDoublingPolyRat0 A B j ^ (a (Fin.last j) : ℕ) *
        iterDoublingPolyRat1 A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [arakelovBasisPolyRat, Fin.prod_univ_castSucc]
  simp [arakelovBasisPolyRat, Fin.init]

private lemma arakelovBasisPolyRat_isHomogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (arakelovBasisPolyRat A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [arakelovBasisPolyRat] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [arakelovBasisPolyRat_succ]
    obtain ⟨hu, hvProp⟩ := iterDoublingPolyRat_isHomogeneous A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (hvProp.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma arakelovBasisPolyRat_linearIndependent {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (arakelovBasisPolyRat A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, arakelovBasisPolyRat, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4,
        (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • arakelovBasisPolyRat A B j b) *
        (iterDoublingPolyRat0 A B j ^ (e : ℕ) * iterDoublingPolyRat1 A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, arakelovBasisPolyRat_succ, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hEvalZero := cubic_comb_coeffs_eq_zero (iterDoublingPolyRat_isRelPrime hΔ j) (iterDoublingPolyRat_isHomogeneous A B j).2
      (iterDoublingPolyRat1_ne_zero hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (arakelovBasisPolyRat_isHomogeneous A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (hEvalZero _) (Fin.init a)

private lemma map_arakelovBasisPoly_eq (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (arakelovBasisPoly A B j a) = arakelovBasisPolyRat A B j a := by
  simp [arakelovBasisPoly, arakelovBasisPolyRat, iterDoublingPolyRat0, iterDoublingPolyRat1, map_prod]

private theorem arakelovBasisLinIndep_holds : ArakelovBasisLinIndepProp := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (arakelovBasisPoly A B j a)) =
      arakelovBasisPolyRat A B j := funext (map_arakelovBasisPoly_eq A B j)
  rw [h]
  exact arakelovBasisPolyRat_linearIndependent hΔ j

private noncomputable def bivarMonomialExpRat (d e : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e + Finsupp.single 1 (d - e)

private lemma bivarMonomialExpRat_zero (d e : ℕ) : bivarMonomialExpRat d e 0 = e := by
  simp [bivarMonomialExpRat]

private lemma bivarMonomialExpRat_one (d e : ℕ) : bivarMonomialExpRat d e 1 = d - e := by
  simp [bivarMonomialExpRat]

private lemma eq_bivarMonomialExpRat_of_degree {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.degree = d) :
    m 0 < d + 1 ∧ m = bivarMonomialExpRat d (m 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i
  · simp [bivarMonomialExpRat_zero]
  · simp only [Fin.mk_one, bivarMonomialExpRat_one]
    omega

private lemma eval_homog_eq_sum_range_rat {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : Fin 2 → ℚ) :
    eval w f =
      ∑ e ∈ range (d + 1), f.coeff (bivarMonomialExpRat d e) * (w 0 ^ e * w 1 ^ (d - e)) := by
  have hinj : Set.InjOn (bivarMonomialExpRat d) (range (d + 1)) := by
    intro a _ b _ h
    simpa [bivarMonomialExpRat_zero] using DFunLike.congr_fun h 0
  have hsub : f.support ⊆ (range (d + 1)).image (bivarMonomialExpRat d) := by
    intro m hm
    have hDegEq : m.degree = d := by
      by_contra hd
      exact (mem_support_iff.mp hm) (hf.coeff_eq_zero hd)
    obtain ⟨h0, hm0⟩ := eq_bivarMonomialExpRat_of_degree hDegEq
    exact mem_image.2 ⟨m 0, mem_range.2 h0, hm0.symm⟩
  rw [eval_eq', sum_subset hsub fun m _ hm => by simp [notMem_support_iff.mp hm], sum_image hinj]
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_two, bivarMonomialExpRat_zero, bivarMonomialExpRat_one]

private lemma homog_eq_zero_of_coeffs_zero {f : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hc : ∀ e < d + 1, f.coeff (bivarMonomialExpRat d e) = 0) : f = 0 := by
  by_contra hNonzeroPoly
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hNonzeroPoly
  have hDegEq : m.degree = d := by
    by_contra hd
    exact hm (hf.coeff_eq_zero hd)
  obtain ⟨h0, hm0⟩ := eq_bivarMonomialExpRat_of_degree hDegEq
  exact hm (by rw [hm0]; exact hc _ h0)

private lemma homog_eq_zero_of_projective_zeros {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d) (w : ι → Fin 2 → ℚ)
    (hcard : Fintype.card ι = d + 1) (hw : ∀ b, w b ≠ 0)
    (hprop : ∀ b b', b ≠ b' → w b 0 * w b' 1 ≠ w b' 0 * w b 1)
    (hEvalZero : ∀ b, eval (w b) f = 0) : f = 0 := by
  set c : ℕ → ℚ := fun e => f.coeff (bivarMonomialExpRat d e) with hc
  set p : Polynomial ℚ := ∑ e ∈ range (d + 1), Polynomial.C (c e) * Polynomial.X ^ e with hp
  have hpc : ∀ m, p.coeff m = if m < d + 1 then c m else 0 := by
    intro m
    simp [hp, Polynomial.finsetSum_coeff]
  have hpe : ∀ b, w b 1 ≠ 0 → w b 1 ^ d * p.eval (w b 0 / w b 1) = 0 := by
    intro b hb
    rw [← hEvalZero b, eval_homog_eq_sum_range_rat hf, hp, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (mem_range.mp he)
    have hPowEq : w b 1 ^ d = w b 1 ^ (d - e) * w b 1 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hPowEq, div_pow, hc]
    field_simp
  have hp0 : p = 0 := by
    set S := univ.filter fun b => w b 1 ≠ 0 with hS
    have hinj : Set.InjOn (fun b => w b 0 / w b 1) S := by
      intro b hb b' hb' h
      by_contra hTermNe
      simp only [hS, mem_coe, mem_filter, mem_univ, true_and] at hb hb'
      exact hprop b b' hTermNe ((div_eq_div_iff hb hb').mp h)
    have hdeg_lt : p.degree < ((S.image fun b => w b 0 / w b 1).card : WithBot ℕ) := by
      rw [card_image_of_injOn hinj]
      by_cases hAllSndNe : ∀ b, w b 1 ≠ 0
      · have hS_eq_univ : S = univ := filter_true_of_mem fun b _ => hAllSndNe b
        rw [hS_eq_univ, card_univ, hcard, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc, ite_eq_right_iff]
        omega
      · simp only [not_forall, not_not] at hAllSndNe
        obtain ⟨b₀, hb₀⟩ := hAllSndNe
        have hx : w b₀ 0 ≠ 0 := by
          intro h0
          apply hw b₀
          ext i
          fin_cases i <;> simp [h0, hb₀]
        have hcd : c d = 0 := by
          have h := hEvalZero b₀
          rw [eval_homog_eq_sum_range_rat hf, sum_eq_single d] at h
          · simpa [hb₀, hx, hc] using h
          · intro e he hTermNe
            have : d - e ≠ 0 := by
              have := mem_range.mp he
              omega
            simp [hb₀, this]
          · intro h
            simp at h
        have hsub : univ.erase b₀ ⊆ S := by
          intro b hb
          simp only [hS, mem_filter, mem_univ, true_and]
          intro h1
          exact hprop b b₀ (ne_of_mem_erase hb) (by simp [h1, hb₀])
        have hcardS : d ≤ S.card := by
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at this
          omega
        refine lt_of_lt_of_le (b := (d : WithBot ℕ)) ?_ (WithBot.coe_le_coe.mpr hcardS)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc]
        split_ifs with h
        · rw [show m = d by omega]
          exact hcd
        · rfl
    have heval_zero : ∀ x ∈ S.image (fun b => w b 0 / w b 1), p.eval x = 0 := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have hb1 : w b 1 ≠ 0 := (mem_filter.mp hb).2
      exact (mul_eq_zero.mp (hpe b hb1)).resolve_left (pow_ne_zero _ hb1)
    by_contra hpne
    have hroots : S.image (fun b => w b 0 / w b 1) ⊆ p.roots.toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (heval_zero x hx))
    have hcard_le : (S.image fun b => w b 0 / w b 1).card ≤ p.natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    rw [Polynomial.degree_eq_natDegree hpne] at hdeg_lt
    exact absurd hdeg_lt (not_lt.mpr (WithBot.coe_le_coe.mpr hcard_le))
  refine homog_eq_zero_of_coeffs_zero hf fun e he => ?_
  have h := congrArg (fun q => Polynomial.coeff q e) hp0
  simp only [hpc, he, ite_true, Polynomial.coeff_zero] at h
  exact h

private lemma isHomogeneous_congr_deg {p : MvPolynomial (Fin 2) ℤ} {m n : ℕ} (h : p.IsHomogeneous m)
    (hmn : m = n) : p.IsHomogeneous n :=
  hmn ▸ h

private lemma intCast_isHomogeneous_zero_int (z : ℤ) : (z : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 := by
  convert isHomogeneous_C (Fin 2) z using 1
  simp

private lemma iterDoublingPoly_isHomogeneous (A B : ℤ) (i : ℕ) (c : Fin 2) :
    (iterDoublingPoly A B i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simpa [iterDoublingPoly] using isHomogeneous_X ℤ _
  | succ i ih =>
    have hU := ih 0
    have hV := ih 1
    have h2 := intCast_isHomogeneous_zero_int 2
    have h4 := intCast_isHomogeneous_zero_int 4
    have h8Homog := intCast_isHomogeneous_zero_int 8
    have hA := intCast_isHomogeneous_zero_int A
    have hB := intCast_isHomogeneous_zero_int B
    push_cast at h2 h4 h8Homog
    fin_cases c
    · show (doublingXMap A B (iterDoublingPoly A B i) 0).IsHomogeneous _
      simp only [doublingXMap, Matrix.cons_val_zero]
      refine ((((isHomogeneous_congr_deg (n := 4 ^ (i + 1)) (hU.pow 4) ?_).sub
        (isHomogeneous_congr_deg (n := 4 ^ (i + 1)) (((h2.mul hA).mul (hU.pow 2)).mul (hV.pow 2))
          ?_)).sub
        (isHomogeneous_congr_deg (n := 4 ^ (i + 1)) (((h8Homog.mul hB).mul hU).mul (hV.pow 3)) ?_)).add
        (isHomogeneous_congr_deg (n := 4 ^ (i + 1)) ((hA.pow 2).mul (hV.pow 4)) ?_)) <;> ring
    · show (doublingXMap A B (iterDoublingPoly A B i) 1).IsHomogeneous _
      simp only [doublingXMap, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine isHomogeneous_congr_deg (n := 4 ^ (i + 1)) ((h4.mul hV).mul
        (((isHomogeneous_congr_deg (n := 3 * 4 ^ i) (hU.pow 3) ?_).add
          (isHomogeneous_congr_deg (n := 3 * 4 ^ i) ((hA.mul hU).mul (hV.pow 2)) ?_)).add
          (isHomogeneous_congr_deg (n := 3 * 4 ^ i) (hB.mul (hV.pow 3)) ?_))) ?_ <;> ring

private lemma sum_three_mul_four_pow_rat (j : ℕ) : ∑ i ∈ range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_pow n 4 (by norm_num)
    omega

private lemma arakelovBasisPoly_isHomogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (arakelovBasisPoly A B j a).IsHomogeneous (4 ^ j - 1) := by
  have h3 : ∀ i : Fin j, 4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ)) =
      3 * 4 ^ (i : ℕ) := by
    intro i
    have := (a i).isLt
    rw [← mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hsum : ∑ i : Fin j, (4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ))) =
      4 ^ j - 1 := by
    rw [sum_congr rfl fun i _ => h3 i, Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i) j,
      sum_three_mul_four_pow_rat]
  rw [← hsum]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    ((iterDoublingPoly_isHomogeneous A B i 0).pow _).mul ((iterDoublingPoly_isHomogeneous A B i 1).pow _)

private lemma cast_eval_int_eq_eval_rat (x : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    ((eval x p : ℤ) : ℚ) = eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) p) := by
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]
  rfl

private theorem linIndepImpliesDetNeZero_holds : LinIndepImpliesDetNeZeroProp := by
  intro hLinIndep A B hAB j v hvProp hprop hDetProp
  set M := arakelovEvalMatrix A B j v with hM
  have hdet' : (M.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hDetProp, map_zero]
  obtain ⟨lam, hlam, hVecMulZero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  set s : (Fin j → Fin 4) → MvPolynomial (Fin 2) ℚ :=
    fun a => map (Int.castRingHom ℚ) (arakelovBasisPoly A B j a) with hs
  have hNonzeroPoly : ∑ a, lam a • s a ≠ 0 := by
    intro h
    apply hlam
    funext a
    exact Fintype.linearIndependent_iff.mp (hLinIndep A B hAB j) lam h a
  have hfh : (∑ a, lam a • s a).IsHomogeneous (4 ^ j - 1) := by
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [smul_eq_C_mul]
    exact ((arakelovBasisPoly_isHomogeneous A B j a).map _).C_mul _
  refine hNonzeroPoly (homog_eq_zero_of_projective_zeros hfh (fun b i => (v b i : ℚ)) ?_ ?_ ?_ ?_)
  · have := Nat.one_le_pow j 4 (by norm_num)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  · intro b h
    apply hvProp b
    funext i
    simpa using congrFun h i
  · intro b b' hTermNe h
    exact hprop b b' hTermNe (by exact_mod_cast h)
  · intro b
    have h := congrFun hVecMulZero b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hM, arakelovEvalMatrix, Matrix.of_apply,
      Pi.zero_apply, eq_intCast, cast_eval_int_eq_eval_rat] at h
    simpa [map_sum, smul_eval, hs] using h


/-! ## Section 3: Bad-Reduction `p`-Adic Determinant Divisibility and Non-Singular Orbit Preservation -/


private theorem exists_common_mod_p_root_of_dvd_discr (A B : ℤ) (p : ℕ) (hp : p.Prime) (hpGe5 : 5 ≤ p)
    (hpD : (p : ℤ) ∣ negCubicDiscr A B) :
    ∃ x₀ : ℤ, (p : ℤ) ∣ x₀ ^ 3 + A * x₀ + B ∧ (p : ℤ) ∣ 3 * x₀ ^ 2 + A := by
  have := Fact.mk hp
  have hD : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpD
    rw [negCubicDiscr] at this
    push_cast at this
    exact this
  have small_nat_ne_zero_zmod : ∀ m : ℕ, m < 5 → 0 < m → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm hm0 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hm0 h
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast small_nat_ne_zero_zmod 2 (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast small_nat_ne_zero_zmod 3 (by norm_num) (by norm_num)
  suffices h : ∃ x : ZMod p, x ^ 3 + A * x + B = 0 ∧ 3 * x ^ 2 + A = 0 by
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨x₀, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨x₀, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    · push_cast; exact h1
    · push_cast; exact h2
  by_cases hA : (A : ZMod p) = 0
  · have hB : (B : ZMod p) = 0 := by
      rw [hA] at hD
      have h27Ne : (27 : ZMod p) ≠ 0 := by
        have : (27 : ZMod p) = 3 ^ 3 := by norm_num
        rw [this]; exact pow_ne_zero 3 h3
      have hB2 : 27 * (B : ZMod p) ^ 2 = 0 := by simpa using hD
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hB2).resolve_left h27Ne)
    exact ⟨0, by simp [hB], by simp [hA]⟩
  · have hTwoANe : (2 * A : ZMod p) ≠ 0 := mul_ne_zero h2 hA
    refine ⟨-3 * B / (2 * A), ?_, ?_⟩
    · set x : ZMod p := -3 * B / (2 * A)
      have hx : 2 * A * x = -3 * B := by simp only [x]; field_simp
      have e : (2 * A : ZMod p) ^ 3 * (x ^ 3 + A * x + B) = 0 := by
        linear_combination ((2 * A * x) ^ 2 - 3 * B * (2 * A * x) + 9 * B ^ 2 + 4 * A ^ 3) * hx
          - B * hD
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 hTwoANe)
    · set x : ZMod p := -3 * B / (2 * A)
      have hx : 2 * A * x = -3 * B := by simp only [x]; field_simp
      have e : (2 * A : ZMod p) ^ 2 * (3 * x ^ 2 + A) = 0 := by
        linear_combination 3 * (2 * A * x - 3 * B) * hx + hD
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hTwoANe)

private def weightedPowerIdeal (q : ℤ) (m : ℕ) : Ideal (MvPolynomial (Fin 2) ℤ) where
  carrier := {G | ∀ s : Fin 2 →₀ ℕ, q ^ (m - s 0) ∣ AddMonoidAlgebra.coeff G s}
  add_mem' := by
    intro F G hF hG s
    show q ^ (m - s 0) ∣ AddMonoidAlgebra.coeff (F + G) s
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact dvd_add (hF s) (hG s)
  zero_mem' := by
    intro s
    simp
  smul_mem' := by
    intro H G hG s
    show q ^ (m - s 0) ∣ AddMonoidAlgebra.coeff (H • G) s
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have hs : x.1 0 + x.2 0 = s 0 := by
      rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hx]
    exact Dvd.dvd.mul_left ((pow_dvd_pow q (by omega)).trans (hG x.2)) _

private theorem mem_weightedPowerIdeal_iff {q : ℤ} {m : ℕ} {G : MvPolynomial (Fin 2) ℤ} :
    G ∈ weightedPowerIdeal q m ↔ ∀ s : Fin 2 →₀ ℕ, q ^ (m - s 0) ∣ G.coeff s :=
  Iff.rfl

private def shiftedMaximalIdeal (q : ℤ) : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0, C q}

private theorem shiftedMaximalIdeal_pow_le_weighted (q : ℤ) (m : ℕ) : shiftedMaximalIdeal q ^ m ≤ weightedPowerIdeal q m := by
  induction m with
  | zero =>
    intro G _
    rw [mem_weightedPowerIdeal_iff]
    intro s
    simp
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr t ht
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp ht
    have hr' : ∀ s : Fin 2 →₀ ℕ, q ^ (m - s 0) ∣ AddMonoidAlgebra.coeff r s := ih hr
    have h1 : X 0 * r ∈ weightedPowerIdeal q (m + 1) := by
      intro s
      classical
      show q ^ (m + 1 - s 0) ∣ AddMonoidAlgebra.coeff (X 0 * r) s
      rw [MvPolynomial.coeff_X_mul' s (0 : Fin 2) r]
      split_ifs with hs
      · have h0 : s 0 ≠ 0 := Finsupp.mem_support_iff.mp hs
        have := hr' (s - Finsupp.single 0 1)
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
        rwa [show m + 1 - s 0 = m - (s 0 - 1) by omega]
      · exact dvd_zero _
    have h2 : C q * r ∈ weightedPowerIdeal q (m + 1) := by
      intro s
      show q ^ (m + 1 - s 0) ∣ AddMonoidAlgebra.coeff (C q * r) s
      rw [MvPolynomial.coeff_C_mul]
      refine (pow_dvd_pow q (by omega : m + 1 - s 0 ≤ m - s 0 + 1)).trans ?_
      rw [pow_succ']
      exact mul_dvd_mul_left q (hr' s)
    have e : r * (c * X 0 + d * C q) = c * (X 0 * r) + d * (C q * r) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

private theorem doublingXMap_mem_addSubgroup {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → R) (M : AddSubgroup R)
    (hM : ∀ a b : ℕ, a + b = 4 → u 0 ^ a * u 1 ^ b ∈ M) (c : Fin 2) : doublingXMap A B u c ∈ M := by
  have hz : ∀ (z : ℤ) (a b : ℕ), a + b = 4 → (z : R) * (u 0 ^ a * u 1 ^ b) ∈ M := by
    intro z a b h
    rw [← zsmul_eq_mul]
    exact M.zsmul_mem (hM a b h) z
  fin_cases c
  · have e : doublingXMap A B u 0 = ((1 : ℤ) : R) * (u 0 ^ 4 * u 1 ^ 0)
        + ((-2 * A : ℤ) : R) * (u 0 ^ 2 * u 1 ^ 2) + ((-8 * B : ℤ) : R) * (u 0 ^ 1 * u 1 ^ 3)
        + ((A ^ 2 : ℤ) : R) * (u 0 ^ 0 * u 1 ^ 4) := by
      simp only [doublingXMap, Matrix.cons_val_zero]
      push_cast
      ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact M.add_mem (M.add_mem (M.add_mem (hz _ 4 0 rfl) (hz _ 2 2 rfl)) (hz _ 1 3 rfl))
      (hz _ 0 4 rfl)
  · have e : doublingXMap A B u 1 = ((4 : ℤ) : R) * (u 0 ^ 3 * u 1 ^ 1)
        + ((4 * A : ℤ) : R) * (u 0 ^ 1 * u 1 ^ 3) + ((4 * B : ℤ) : R) * (u 0 ^ 0 * u 1 ^ 4) := by
      simp only [doublingXMap, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact M.add_mem (M.add_mem (hz _ 3 1 rfl) (hz _ 1 3 rfl)) (hz _ 0 4 rfl)

private theorem map_doublingXMap_apply {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : ℤ)
    (u : Fin 2 → R) (c : Fin 2) : φ (doublingXMap A B u c) = doublingXMap A B (fun c => φ (u c)) c := by
  fin_cases c
  · simp [doublingXMap, map_ofNat φ 2, map_ofNat φ 8]
  · simp [doublingXMap, map_ofNat φ 4]

private def shiftedIterDoublingPoly (A B x₀ : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![X 0 + C x₀ * X 1, X 1]
  | i + 1 => doublingXMap A B (shiftedIterDoublingPoly A B x₀ i)

private theorem eval_shiftedIterDoublingPoly (A B x₀ : ℤ) (v : Fin 2 → ℤ) (i : ℕ) (c : Fin 2) :
    eval ![v 0 - x₀ * v 1, v 1] (shiftedIterDoublingPoly A B x₀ i c) = eval v (iterDoublingPoly A B i c) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simp [shiftedIterDoublingPoly, iterDoublingPoly]
  | succ i ih =>
    rw [shiftedIterDoublingPoly, iterDoublingPoly, map_doublingXMap_apply, map_doublingXMap_apply]
    congr 1
    funext c
    exact ih c

private theorem shiftedIterDoublingPoly_isHomogeneous (A B x₀ : ℤ) (i : ℕ) (c : Fin 2) :
    (shiftedIterDoublingPoly A B x₀ i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero =>
    fin_cases c
    · simpa [shiftedIterDoublingPoly] using (isHomogeneous_X ℤ (0 : Fin 2)).add (isHomogeneous_C_mul_X x₀ 1)
    · simpa [shiftedIterDoublingPoly] using isHomogeneous_X ℤ (1 : Fin 2)
  | succ i ih =>
    rw [shiftedIterDoublingPoly, ← mem_homogeneousSubmodule, ← Submodule.mem_toAddSubgroup]
    refine doublingXMap_mem_addSubgroup A B _ _ (fun a b hab => ?_) c
    rw [Submodule.mem_toAddSubgroup, mem_homogeneousSubmodule]
    have h := ((ih 0).pow a).mul ((ih 1).pow b)
    rwa [← mul_add, hab, ← pow_succ] at h

private theorem shiftedIterDoublingPoly_one_mem (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (c : Fin 2) : shiftedIterDoublingPoly A B x₀ 1 c ∈ shiftedMaximalIdeal q := by
  obtain ⟨α, hα⟩ := hf
  obtain ⟨β, hβ⟩ := hd
  have hα' := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) ℤ) hα
  have hβ' := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) ℤ) hβ
  push_cast at hα' hβ'
  have hY : (X 0 : MvPolynomial (Fin 2) ℤ) ∈ shiftedMaximalIdeal q := Ideal.subset_span (by simp)
  have hq : ((q : ℤ) : MvPolynomial (Fin 2) ℤ) ∈ shiftedMaximalIdeal q := by
    rw [← eq_intCast C q]
    exact Ideal.subset_span (by simp)
  have hC : (C x₀ : MvPolynomial (Fin 2) ℤ) = (x₀ : MvPolynomial (Fin 2) ℤ) := eq_intCast C x₀
  set Y : MvPolynomial (Fin 2) ℤ := X 0
  set Z : MvPolynomial (Fin 2) ℤ := X 1
  have hF : (Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3 ∈ shiftedMaximalIdeal q := by
    have e : (Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3
        = Y * (Y ^ 2 + 3 * x₀ * Y * Z)
          + (q : MvPolynomial (Fin 2) ℤ) * (β * Y * Z ^ 2 + α * Z ^ 3) := by
      linear_combination Z ^ 3 * hα' + Y * Z ^ 2 * hβ'
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hY) (Ideal.mul_mem_right _ _ hq)
  have hG : 3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2 ∈ shiftedMaximalIdeal q := by
    have e : 3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2
        = Y * (3 * Y + 6 * x₀ * Z) + (q : MvPolynomial (Fin 2) ℤ) * (β * Z ^ 2) := by
      linear_combination Z ^ 2 * hβ'
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hY) (Ideal.mul_mem_right _ _ hq)
  fin_cases c
  · have e : shiftedIterDoublingPoly A B x₀ 1 0 = (3 * (Y + x₀ * Z) ^ 2 + A * Z ^ 2) ^ 2
        - 8 * (Y + x₀ * Z) * ((Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3) := by
      simp only [shiftedIterDoublingPoly, doublingXMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hC]
      ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hG 2 (by norm_num)) (Ideal.mul_mem_left _ _ hF)
  · have e : shiftedIterDoublingPoly A B x₀ 1 1
        = 4 * Z * ((Y + x₀ * Z) ^ 3 + A * (Y + x₀ * Z) * Z ^ 2 + B * Z ^ 3) := by
      simp only [shiftedIterDoublingPoly, doublingXMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hC]
      ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact Ideal.mul_mem_left _ _ hF

private theorem shiftedIterDoublingPoly_succ_mem_pow (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (i : ℕ) (c : Fin 2) :
    shiftedIterDoublingPoly A B x₀ (i + 1) c ∈ shiftedMaximalIdeal q ^ 4 ^ i := by
  induction i generalizing c with
  | zero => simpa using shiftedIterDoublingPoly_one_mem A B x₀ q hf hd c
  | succ i ih =>
    rw [shiftedIterDoublingPoly, ← Submodule.mem_toAddSubgroup]
    refine doublingXMap_mem_addSubgroup A B _ _ (fun a b hab => ?_) c
    rw [Submodule.mem_toAddSubgroup]
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (ih 0) a) (Ideal.pow_mem_pow (ih 1) b)
    rwa [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, hab, ← pow_succ] at h

private def shiftedArakelovBasisPoly (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, shiftedIterDoublingPoly A B x₀ i 0 ^ (a i : ℕ) * shiftedIterDoublingPoly A B x₀ i 1 ^ (3 - (a i : ℕ))

private theorem eval_shiftedArakelovBasisPoly (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) (v : Fin 2 → ℤ) :
    eval ![v 0 - x₀ * v 1, v 1] (shiftedArakelovBasisPoly A B x₀ j a) = eval v (arakelovBasisPoly A B j a) := by
  simp [shiftedArakelovBasisPoly, arakelovBasisPoly, map_prod, eval_shiftedIterDoublingPoly]

private theorem sum_three_mul_four_pow_shifted (j : ℕ) : ∑ i ∈ Finset.range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega

private theorem shiftedArakelovBasisPoly_isHomogeneous (A B x₀ : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (shiftedArakelovBasisPoly A B x₀ j a).IsHomogeneous (4 ^ j - 1) := by
  have h := IsHomogeneous.prod Finset.univ
    (fun i : Fin j => shiftedIterDoublingPoly A B x₀ i 0 ^ (a i : ℕ) * shiftedIterDoublingPoly A B x₀ i 1 ^ (3 - (a i : ℕ)))
    (fun i : Fin j => 3 * 4 ^ (i : ℕ)) (fun i _ => ?_)
  · rwa [Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i), sum_three_mul_four_pow_shifted] at h
  · have hi := ((shiftedIterDoublingPoly_isHomogeneous A B x₀ i 0).pow (a i : ℕ)).mul
      ((shiftedIterDoublingPoly_isHomogeneous A B x₀ i 1).pow (3 - (a i : ℕ)))
    have ha : (a i : ℕ) ≤ 3 := by omega
    rwa [← mul_add, Nat.add_sub_cancel' ha, Nat.mul_comm (4 ^ (i : ℕ)) 3] at hi

private theorem shiftedArakelovBasisPoly_mem_pow (A B x₀ q : ℤ) (hf : q ∣ x₀ ^ 3 + A * x₀ + B)
    (hd : q ∣ 3 * x₀ ^ 2 + A) (j : ℕ) (hj : 1 ≤ j) (a : Fin j → Fin 4) :
    shiftedArakelovBasisPoly A B x₀ j a ∈ shiftedMaximalIdeal q ^ (4 ^ (j - 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [shiftedArakelovBasisPoly, Fin.prod_univ_succ, Nat.add_sub_cancel, ← sum_three_mul_four_pow_shifted,
    ← Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i), ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ => ?_)
  have ha : (a i.succ : ℕ) ≤ 3 := by omega
  have h := Ideal.mul_mem_mul
    (Ideal.pow_mem_pow (shiftedIterDoublingPoly_succ_mem_pow A B x₀ q hf hd i 0) (a i.succ : ℕ))
    (Ideal.pow_mem_pow (shiftedIterDoublingPoly_succ_mem_pow A B x₀ q hf hd i 1) (3 - (a i.succ : ℕ)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' ha, mul_comm] at h
  simpa [Fin.val_succ] using h

private def bivarMonomialExpInt (d t : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 t + Finsupp.single 1 (d - t)

private theorem bivarMonomialExpInt_zero (d t : ℕ) : bivarMonomialExpInt d t 0 = t := by
  simp [bivarMonomialExpInt]

private theorem eval_homog_eq_sum_range_int {G : MvPolynomial (Fin 2) ℤ} {d : ℕ}
    (hG : G.IsHomogeneous d) (w : Fin 2 → ℤ) :
    eval w G = ∑ t ∈ Finset.range (d + 1),
      G.coeff (bivarMonomialExpInt d t) * (w 0 ^ t * w 1 ^ (d - t)) := by
  rw [eval_eq']
  have hsub : G.support ⊆ (Finset.range (d + 1)).image (bivarMonomialExpInt d) := by
    intro s hs
    have hDegEq : s.degree = d := by
      by_contra h
      exact (mem_support_iff.mp hs) (hG.coeff_eq_zero h)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hDegEq
    refine Finset.mem_image.mpr ⟨s 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext i
    fin_cases i
    · simp [bivarMonomialExpInt]
    · simp [bivarMonomialExpInt]
      omega
  rw [Finset.sum_subset hsub (fun s _ hs => by rw [notMem_support_iff.mp hs, zero_mul]),
    Finset.sum_image (fun t _ t' _ h => by
      simpa [bivarMonomialExpInt_zero] using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [bivarMonomialExpInt, Fin.prod_univ_two]

private theorem prod_col_factor_dvd_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (e : ι → ℤ) (h : ∀ a c, e c ∣ M a c) : (∏ c, e c) ∣ M.det := by
  have h' : ∀ a c, ∃ r, M a c = e c * r := h
  choose N hN using h'
  have hM : M = Matrix.of fun a c => e c * Matrix.of N a c := by
    ext a c
    exact hN a c
  rw [hM, Matrix.det_mul_row]
  exact dvd_mul_right _ _

private theorem sum_rev_sub_eq_binom (n k : ℕ) (h : n ≤ k) :
    ∑ t ∈ Finset.range k, (n - 1 - t) = n * (n - 1) / 2 := by
  induction k, h using Nat.le_induction with
  | base => rw [← Finset.sum_range_id]; exact Finset.sum_range_reflect (fun t => t) n
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    omega

private theorem badPrimeDetDivisibility_holds : BadPrimeDetDivisibilityProp := by
  intro A B _ p hp hpGe5 hpD j hj v
  obtain ⟨x₀, hf, hd⟩ := exists_common_mod_p_root_of_dvd_discr A B p hp hpGe5 hpD
  have hnk : 4 ^ (j - 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
  have hk : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
  let e : (Fin j → Fin 4) ≃ Fin (4 ^ j) := Fintype.equivFinOfCardEq hcard
  let w : (Fin j → Fin 4) → Fin 2 → ℤ := fun b => ![v b 0 - x₀ * v b 1, v b 1]
  let coeffMat : Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ := Matrix.of fun a c =>
    (shiftedArakelovBasisPoly A B x₀ j a).coeff (bivarMonomialExpInt (4 ^ j - 1) (e c))
  let monomialMat : Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ := Matrix.of fun c b =>
    w b 0 ^ (e c : ℕ) * w b 1 ^ (4 ^ j - 1 - (e c : ℕ))
  have hM : arakelovEvalMatrix A B j v = coeffMat * monomialMat := by
    ext a b
    simp only [arakelovEvalMatrix, Matrix.of_apply, Matrix.mul_apply, coeffMat, monomialMat]
    rw [← eval_shiftedArakelovBasisPoly A B x₀ j a (v b),
      eval_homog_eq_sum_range_int (shiftedArakelovBasisPoly_isHomogeneous A B x₀ j a),
      Nat.sub_add_cancel hk, Finset.sum_range]
    refine (Equiv.sum_comp e (fun t : Fin (4 ^ j) =>
      (shiftedArakelovBasisPoly A B x₀ j a).coeff (bivarMonomialExpInt (4 ^ j - 1) t) *
        (w b 0 ^ (t : ℕ) * w b 1 ^ (4 ^ j - 1 - (t : ℕ))))).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [w]
  rw [hM, Matrix.det_mul]
  refine Dvd.dvd.mul_right ?_ _
  have hcol : ∀ a c, (p : ℤ) ^ (4 ^ (j - 1) - 1 - (e c : ℕ)) ∣ coeffMat a c := by
    intro a c
    have := mem_weightedPowerIdeal_iff.mp
      (shiftedMaximalIdeal_pow_le_weighted _ _ (shiftedArakelovBasisPoly_mem_pow A B x₀ p hf hd j hj a))
      (bivarMonomialExpInt (4 ^ j - 1) (e c))
    rwa [bivarMonomialExpInt_zero] at this
  have h := prod_col_factor_dvd_det coeffMat _ hcol
  rwa [Finset.prod_pow_eq_pow_sum,
    Equiv.sum_comp e (fun t : Fin (4 ^ j) => 4 ^ (j - 1) - 1 - (t : ℕ)),
    Fin.sum_univ_eq_sum_range (fun t => 4 ^ (j - 1) - 1 - t),
    sum_rev_sub_eq_binom _ _ hnk] at h

private lemma mod_p_singular_of_dvd_doubling {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (hpGe5 : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ doublingXMap A B ![a, b] 0)
    (hV : (p : ℤ) ∣ doublingXMap A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [doublingXMap, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact hpPrimeInt.not_isUnit (hab.isUnit_of_dvd' (hpPrimeInt.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases hpPrimeInt.dvd_or_dvd hV with hFourBMul | hF
    · rcases hpPrimeInt.dvd_or_dvd hFourBMul with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, hpPrimeInt.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private lemma padic_integral_and_pos_of_cleared_denom {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    IsPadicIntegralRat p q ∧ ((p : ℤ) ∣ n → IsPadicPosValRat p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [IsPadicIntegralRat], fun _ => Or.inl rfl⟩
  have hbNeZero : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hBMemRoots : (b : ℚ) ≠ 0 := by exact_mod_cast hbNeZero
  have hValEq : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ hBMemRoots),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [IsPadicIntegralRat, hValEq]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    simp [hq, hBMemRoots] at h
  rw [hValEq]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 hnNeZero
  · exact_mod_cast h1

private theorem nonSingularCoprimeStep_holds : NonSingularCoprimeStepProp := by
  intro A B _ p hp hpGe5 P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ doublingXMap A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ doublingXMap A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := mod_p_singular_of_dvd_doubling hp hpGe5 hab hU hV
  have ht0 := congrFun ht 0
  have ht1 := congrFun ht 1
  cases P with
  | zero =>
    have hbNeZero : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using ht1
    exact hb (by rw [show b = 0 by exact_mod_cast hbNeZero]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at ht0 ht1
    have hx : x * (b : ℚ) ^ 1 = a := by rw [ht0, ht1]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [shortWeierstrass] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(padic_integral_and_pos_of_cleared_denom hb hx).1, ?_,
      (padic_integral_and_pos_of_cleared_denom hb hg).2 hG⟩
    rcases (padic_integral_and_pos_of_cleared_denom hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega


/-! ## Section 4: Archimedean/Padic Determinant Synthesis and Canonical-Naive Height Comparison -/


private lemma eval_doublingXMap_comm_arch (A B : ℤ) (w : Fin 2 → ℤ) (p : Fin 2 → MvPolynomial (Fin 2) ℤ) :
    (fun k ↦ MvPolynomial.eval w (doublingXMap A B p k)) =
      doublingXMap A B (fun k ↦ MvPolynomial.eval w (p k)) := by
  funext k
  fin_cases k <;> simp [doublingXMap]

private lemma eval_iterDoublingPoly_eq_iterate_arch (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ MvPolynomial.eval w (iterDoublingPoly A B i k)) = (doublingXMap A B)^[i] w := by
  induction i with
  | zero =>
    funext k
    fin_cases k <;> simp [iterDoublingPoly]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact eval_doublingXMap_comm_arch A B w (iterDoublingPoly A B i)

private lemma eval_iterDoublingPoly_apply_arch (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (iterDoublingPoly A B i k) = (doublingXMap A B)^[i] w k :=
  congrFun (eval_iterDoublingPoly_eq_iterate_arch A B w i) k

private lemma cast_doublingXMap_real (A B : ℤ) (v : Fin 2 → ℤ) :
    (fun k ↦ ((doublingXMap A B v k : ℤ) : ℝ)) = doublingXMap A B (fun k ↦ (v k : ℝ)) := by
  funext k
  fin_cases k <;> simp [doublingXMap]

private lemma cast_iterate_doublingXMap_real (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ (((doublingXMap A B)^[i] v k : ℤ) : ℝ)) =
      (doublingXMap A B)^[i] (fun k ↦ (v k : ℝ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact cast_doublingXMap_real A B _

private lemma cast_iterate_doublingXMap_real_apply (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    (((doublingXMap A B)^[i] v k : ℤ) : ℝ) = (doublingXMap A B)^[i] (fun k ↦ (v k : ℝ)) k :=
  congrFun (cast_iterate_doublingXMap_real A B v i) k

private lemma doublingXMap_mul_right_vec (A B g a b : ℤ) :
    doublingXMap A B ![a * g, b * g] = g ^ 4 • doublingXMap A B ![a, b] := by
  funext k
  fin_cases k <;> simp [doublingXMap] <;> ring

private lemma doublingXMap_ne_zero_of_ne_zero (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) : doublingXMap A B w ≠ 0 := by
  have hg : 0 < Int.gcd (w 0) (w 1) := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
    rintro ⟨h0, h1⟩
    apply hw
    funext k
    fin_cases k <;> simp [h0, h1]
  obtain ⟨g, a, b, hg0, hab, ha, hb⟩ := Int.exists_gcd_one' hg
  have hwe : w = ![a * g, b * g] := by
    funext k
    fin_cases k <;> simp [ha, hb]
  intro h0
  rw [hwe, doublingXMap_mul_right_vec] at h0
  have hPowFourNe : (g : ℤ) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg0.ne')
  have h1 : doublingXMap A B ![a, b] = 0 := by
    funext k
    have h := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left hPowFourNe
  have hDvdProp := hC A B hD a b (Int.isCoprime_iff_gcd_eq_one.mpr hab)
  rw [h1] at hDvdProp
  have h4 : (4 : ℤ) * negCubicDiscr A B = 0 := by simpa using hDvdProp
  exact hD (by linarith)

private lemma iterate_doublingXMap_ne_zero (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) (i : ℕ) : (doublingXMap A B)^[i] w ≠ 0 := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact doublingXMap_ne_zero_of_ne_zero hC hD ih

private lemma norm_cast_real_vec2 (w : Fin 2 → ℤ) : ‖(fun k ↦ (w k : ℝ))‖ = ‖w‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm w k
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    simpa [Int.norm_eq_abs] using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma one_le_norm_cast_vec2 {w : Fin 2 → ℤ} (hw : w ≠ 0) :
    1 ≤ ‖(fun k ↦ (w k : ℝ))‖ := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h
    exact hw (funext fun k ↦ not_not.mp fun hk ↦ h ⟨k, hk⟩)
  calc (1 : ℝ) ≤ |(w k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
    _ ≤ _ := by simpa using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma four_pow_step_lower {L : ℕ → ℝ} {c : ℝ} (h : ∀ i, 4 * L i ≤ L (i + 1) + c) :
    ∀ d i, 4 ^ d * L i ≤ L (i + d) + c * (4 ^ d - 1) / 3
  | 0, i => by simp
  | d + 1, i => by
    have h1 := four_pow_step_lower h d (i + 1)
    have h2 := h i
    rw [show i + 1 + d = i + (d + 1) by ring] at h1
    have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
    calc (4 : ℝ) ^ (d + 1) * L i = 4 ^ d * (4 * L i) := by ring
      _ ≤ 4 ^ d * (L (i + 1) + c) := mul_le_mul_of_nonneg_left h2 h4
      _ = 4 ^ d * L (i + 1) + 4 ^ d * c := by ring
      _ ≤ L (i + (d + 1)) + c * (4 ^ d - 1) / 3 + 4 ^ d * c := by linarith
      _ = L (i + (d + 1)) + c * (4 ^ (d + 1) - 1) / 3 := by ring

private lemma three_mul_step_le_div_four_pow {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, 4 * L i ≤ L (i + 1) + c) {i m : ℕ} (hiLeM : i ≤ m) :
    3 * L i ≤ 3 * 4 ^ i / 4 ^ m * L m + c := by
  have key := four_pow_step_lower h (m - i) i
  rw [Nat.add_sub_of_le hiLeM] at key
  have hm : (4 : ℝ) ^ m = 4 ^ i * 4 ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le hiLeM]
  have hFourPowIPos : (0 : ℝ) < 4 ^ i := by positivity
  have hFourPowSubPos : (0 : ℝ) < 4 ^ (m - i) := by positivity
  set q : ℝ := 4 ^ (m - i)
  have e : 3 * 4 ^ i / 4 ^ m * L m = 3 * L m / q := by
    rw [hm]
    field_simp
  have h2 : 3 * L i * q ≤ 3 * L m + c * q := by nlinarith
  rw [e, div_add' _ _ _ hFourPowSubPos.ne', le_div_iff₀ hFourPowSubPos]
  exact h2

private lemma sum_fin_three_mul_four_pow_real (j : ℕ) :
    ∑ i : Fin j, (3 : ℝ) * 4 ^ (i : ℕ) = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private lemma sum_three_mul_step_le {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, 4 * L i ≤ L (i + 1) + c) {j m : ℕ} (hjm : j ≤ m) :
    ∑ i : Fin j, 3 * L i ≤ ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
  calc ∑ i : Fin j, 3 * L i ≤ ∑ i : Fin j, (3 * 4 ^ (i : ℕ) / 4 ^ m * L m + c) :=
        Finset.sum_le_sum fun i _ ↦ three_mul_step_le_div_four_pow hc h (by have := i.isLt; omega)
    _ = ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, sum_fin_three_mul_four_pow_real]
        simp

private lemma abs_arakelovEvalMatrix_entry_le (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    |((arakelovEvalMatrix A B j v a b : ℤ) : ℝ)| ≤
      ∏ i : Fin j, ‖(doublingXMap A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))‖ ^ 3 := by
  have hEntryCast : ((arakelovEvalMatrix A B j v a b : ℤ) : ℝ) = ∏ i : Fin j,
      (doublingXMap A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 0 ^ (a i : ℕ) *
      (doublingXMap A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 1 ^ (3 - (a i : ℕ)) := by
    simp only [arakelovEvalMatrix, Matrix.of_apply, arakelovBasisPoly, map_prod, map_mul, map_pow,
      Int.cast_prod, Int.cast_mul, Int.cast_pow, eval_iterDoublingPoly_apply_arch, cast_iterate_doublingXMap_real_apply]
  rw [hEntryCast, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  set x := (doublingXMap A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))
  have h0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 0)
  have h1 : |x 1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 1)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by have := (a i).isLt; omega
  rw [abs_mul, abs_pow, abs_pow]
  calc |x 0| ^ (a i : ℕ) * |x 1| ^ (3 - (a i : ℕ))
        ≤ ‖x‖ ^ (a i : ℕ) * ‖x‖ ^ (3 - (a i : ℕ)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 _) (pow_le_pow_left₀ (abs_nonneg _) h1 _)
          (by positivity) (by positivity)
    _ = ‖x‖ ^ 3 := by rw [← pow_add, ha]

private lemma abs_det_le_factorial_mul_prod_col {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (R : n → ℝ) (hM : ∀ a b, |M a b| ≤ R b) : |M.det| ≤ (Fintype.card n).factorial * ∏ b, R b := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  calc |M.det| = abv M.det := rfl
    _ = abv (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        congr_arg abv (Matrix.det_apply _)
    _ ≤ ∑ σ : Equiv.Perm n, abv (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, abv (M (σ i) i) :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, R i :=
        Finset.sum_le_sum fun σ _ ↦
          Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) fun i _ ↦ hM (σ i) i
    _ = (Fintype.card n).factorial * ∏ b, R b := by
        simp [Fintype.card_perm]

private theorem archimedeanStepToLogDet_holds : ArchimedeanStepToLogDetProp := by
  rintro ⟨C0, hC0Bound⟩ hC
  refine ⟨max C0 0, fun A B hD j m v hjm hvProp ↦ ?_⟩
  have hJProp : 0 ≤ logCurveHeight A B := Real.log_nonneg (le_max_of_le_right (by norm_num))
  have hc : 0 ≤ max C0 0 * logCurveHeight A B := mul_nonneg (le_max_right _ _) hJProp
  have hStep : ∀ u : Fin 2 → ℝ, u ≠ 0 →
      4 * Real.log ‖u‖ ≤ Real.log ‖doublingXMap A B u‖ + max C0 0 * logCurveHeight A B := by
    intro u hu
    have h1 := (abs_le.mp (hC0Bound A B hD u hu)).1
    have h2 : C0 * logCurveHeight A B ≤ max C0 0 * logCurveHeight A B :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hJProp
    linarith
  obtain ⟨x, hxe⟩ : ∃ x : (Fin j → Fin 4) → ℕ → Fin 2 → ℝ,
      ∀ b i, x b i = (doublingXMap A B)^[i] (fun k ↦ (v b k : ℝ)) := ⟨_, fun _ _ ↦ rfl⟩
  have hx1 : ∀ b i, 1 ≤ ‖x b i‖ := by
    intro b i
    have h := one_le_norm_cast_vec2 (iterate_doublingXMap_ne_zero hC hD (hvProp b) i)
    rwa [cast_iterate_doublingXMap_real, ← hxe] at h
  have hL : ∀ b i, 4 * Real.log ‖x b i‖ ≤
      Real.log ‖x b (i + 1)‖ + max C0 0 * logCurveHeight A B := by
    intro b i
    have hTermNe : x b i ≠ 0 := fun h ↦ by
      have h' := hx1 b i
      rw [h, norm_zero] at h'
      norm_num at h'
    have h := hStep _ hTermNe
    rwa [hxe b (i + 1), Function.iterate_succ_apply', ← hxe]
  have hR1 : ∀ b, 1 ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ by
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ one_le_pow₀ (hx1 b i)
  have hProdNormPos : ∀ b, 0 < ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ one_pos.trans_le (hR1 b)
  have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
  have hDetProp : |((arakelovEvalMatrix A B j v).det : ℝ)| ≤
      ((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    rw [Int.cast_det, ← hcard]
    refine abs_det_le_factorial_mul_prod_col _ (fun b ↦ ∏ i : Fin j, ‖x b i‖ ^ 3) fun a b ↦ ?_
    simp only [Matrix.map_apply, hxe]
    exact abs_arakelovEvalMatrix_entry_le A B j v a b
  have hk : (1 : ℝ) ≤ ((4 ^ j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hOneLeProd : (1 : ℝ) ≤ ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    calc (1 : ℝ) = ∏ _b : Fin j → Fin 4, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun b _ ↦ hR1 b
  have hLogDetLe : Real.log |((arakelovEvalMatrix A B j v).det : ℝ)| ≤
      Real.log (((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3) := by
    rcases eq_or_ne ((arakelovEvalMatrix A B j v).det : ℝ) 0 with h0 | h0
    · rw [h0, abs_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk hOneLeProd)
    · exact Real.log_le_log (abs_pos.mpr h0) hDetProp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun b _ ↦ (hProdNormPos b).ne')] at hLogDetLe
  refine hLogDetLe.trans (add_le_add le_rfl (Finset.sum_le_sum fun b _ ↦ ?_))
  rw [Real.log_prod (fun (i : Fin j) _ ↦ pow_ne_zero _ (one_pos.trans_le (hx1 b i)).ne')]
  simp only [Real.log_pow]
  have hs : ∑ i : Fin j, 3 * Real.log ‖x b i‖ ≤
      ((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖x b m‖ + j * (max C0 0 * logCurveHeight A B) :=
    sum_three_mul_step_le (L := fun i ↦ Real.log ‖x b i‖) hc (hL b) hjm
  have e : ‖x b m‖ = ‖(doublingXMap A B)^[m] (v b)‖ := by
    rw [hxe, ← cast_iterate_doublingXMap_real, norm_cast_real_vec2]
  have hj : (0 : ℝ) ≤ j * (max C0 0 * logCurveHeight A B) := mul_nonneg (Nat.cast_nonneg _) hc
  rw [e] at hs
  linarith

private lemma doublingXMap_smul_int_fn (A B c : ℤ) (w : Fin 2 → ℤ) :
    doublingXMap A B (fun k => c * w k) = fun k => c ^ 4 * doublingXMap A B w k := by
  funext k
  fin_cases k <;> simp [doublingXMap] <;> ring

private lemma eval_doublingXMap_comm_padic (A B : ℤ) (w : Fin 2 → ℤ) (P : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (k : Fin 2) :
    MvPolynomial.eval w (doublingXMap A B P k) = doublingXMap A B (fun t => MvPolynomial.eval w (P t)) k := by
  fin_cases k <;> simp [doublingXMap]

private lemma eval_iterDoublingPoly_apply_padic (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (iterDoublingPoly A B i k) = (doublingXMap A B)^[i] w k := by
  induction i generalizing k with
  | zero => fin_cases k <;> simp [iterDoublingPoly]
  | succ i ih =>
    rw [iterDoublingPoly, eval_doublingXMap_comm_padic, Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih t

private lemma gcd_doublingXMap_ne_zero_and_padic_le (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {p : ℕ} [Fact p.Prime] (W : Fin 2 → ℤ) (hW : Int.gcd (W 0) (W 1) ≠ 0) :
    Int.gcd (doublingXMap A B W 0) (doublingXMap A B W 1) ≠ 0 ∧
      padicValNat p (Int.gcd (doublingXMap A B W 0) (doublingXMap A B W 1)) ≤
        4 * padicValNat p (Int.gcd (W 0) (W 1)) + padicValInt p (4 * negCubicDiscr A B) := by
  set g := Int.gcd (W 0) (W 1) with hg
  have hGPos : 0 < g := Nat.pos_of_ne_zero hW
  set a := W 0 / (g : ℤ) with ha
  set b := W 1 / (g : ℤ) with hb
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hGPos)
  have hWeq : W = fun k => (g : ℤ) * (![a, b] : Fin 2 → ℤ) k := by
    funext k
    fin_cases k
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left (W 0) (W 1))).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right (W 0) (W 1))).symm
  have hc := hC A B hD a b hab
  set c := Int.gcd (doublingXMap A B ![a, b] 0) (doublingXMap A B ![a, b] 1) with hcGcdDef
  have hFourDiscrNe : (4 * negCubicDiscr A B) ≠ 0 := mul_ne_zero (by norm_num) hD
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hc
    exact hFourDiscrNe hc
  have key : Int.gcd (doublingXMap A B W 0) (doublingXMap A B W 1) = g ^ 4 * c := by
    rw [hWeq, doublingXMap_smul_int_fn]
    simp only
    rw [Int.gcd_mul_left]
    simp [c, Int.natAbs_pow]
  have hPowFourNe : g ^ 4 ≠ 0 := pow_ne_zero _ hW
  refine ⟨key ▸ mul_ne_zero hPowFourNe hc0, ?_⟩
  rw [key, padicValNat.mul hPowFourNe hc0, padicValNat.pow g 4]
  have hcle : padicValNat p c ≤ padicValInt p (4 * negCubicDiscr A B) := by
    have hdvd : c ∣ (4 * negCubicDiscr A B).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hc
      simpa using this
    have hTermNe : (4 * negCubicDiscr A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hFourDiscrNe
    rw [padicValInt]
    exact (padicValNat_dvd_iff_le hTermNe).mp ((pow_padicValNat_dvd (n := c)).trans hdvd)
  omega

private def iterGcdPadicVal (A B : ℤ) (p : ℕ) (w : Fin 2 → ℤ) (i : ℕ) : ℕ :=
  padicValNat p (Int.gcd ((doublingXMap A B)^[i] w 0) ((doublingXMap A B)^[i] w 1))

private lemma iterate_gcd_ne_zero (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i : ℕ) :
    Int.gcd ((doublingXMap A B)^[i] w 0) ((doublingXMap A B)^[i] w 1) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction i with
  | zero => simp [Int.isCoprime_iff_gcd_eq_one.mp hw]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (gcd_doublingXMap_ne_zero_and_padic_le (p := 2) hC hD _ ih).1

private lemma iterGcdPadicVal_step_bound (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i k : ℕ) :
    3 * iterGcdPadicVal A B p w (i + k) + padicValInt p (4 * negCubicDiscr A B) ≤
      4 ^ k * (3 * iterGcdPadicVal A B p w i + padicValInt p (4 * negCubicDiscr A B)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (gcd_doublingXMap_ne_zero_and_padic_le (p := p) hC hD _
      (iterate_gcd_ne_zero hC hD w hw (i + k))).2
    have hs : iterGcdPadicVal A B p w (i + (k + 1)) ≤
        4 * iterGcdPadicVal A B p w (i + k) + padicValInt p (4 * negCubicDiscr A B) := by
      rw [iterGcdPadicVal, ← add_assoc, Function.iterate_succ_apply']
      exact h
    rw [pow_succ]
    nlinarith

private lemma iterGcdPadicVal_weighted_le_sum (hC : DoublingCoprimeGcdProp) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) {j m : ℕ} (hjm : j ≤ m) :
    ((4 : ℝ) ^ j - 1) / 4 ^ m * (iterGcdPadicVal A B p w m : ℝ) -
        3 * j * (padicValInt p (4 * negCubicDiscr A B) : ℝ) ≤
      ((∑ i : Fin j, 3 * iterGcdPadicVal A B p w i : ℕ) : ℝ) := by
  set d : ℝ := (padicValInt p (4 * negCubicDiscr A B) : ℝ) with hd
  set em : ℝ := (iterGcdPadicVal A B p w m : ℝ) with hem
  have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hi : ∀ i : Fin j, 3 * (4 : ℝ) ^ (i : ℕ) * (em / 4 ^ m) - d ≤
      3 * (iterGcdPadicVal A B p w i : ℝ) := by
    intro i
    have hle : (i : ℕ) ≤ m := by omega
    have h := iterGcdPadicVal_step_bound (p := p) hC hD w hw i (m - i)
    rw [Nat.add_sub_cancel' hle] at h
    have hr : 3 * em + d ≤ (4 : ℝ) ^ (m - i) * (3 * (iterGcdPadicVal A B p w i : ℝ) + d) := by
      rw [hd, hem]
      exact_mod_cast h
    have h4 : (4 : ℝ) ^ m = 4 ^ (i : ℕ) * 4 ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hpos : (0 : ℝ) < 4 ^ (i : ℕ) := by positivity
    have hFourPowDiffPos : (0 : ℝ) < 4 ^ (m - i) := by positivity
    rw [mul_div_assoc', sub_le_iff_le_add, div_le_iff₀ (by positivity), h4]
    nlinarith [mul_le_mul_of_nonneg_left hr hpos.le, mul_nonneg hpos.le hdNonneg,
      mul_nonneg (mul_nonneg hpos.le hFourPowDiffPos.le) hdNonneg]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, 3 * (4 : ℝ) ^ i = 4 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => 3 * (4 : ℝ) ^ i) j, hgeom] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast
  have hj : (0 : ℝ) ≤ j * d := mul_nonneg (Nat.cast_nonneg _) hdNonneg
  calc ((4 : ℝ) ^ j - 1) / 4 ^ m * em - 3 * j * d
      ≤ (4 ^ j - 1) * (em / 4 ^ m) - j * d := by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith
    _ ≤ _ := hsum

private lemma prime_pow_sum_dvd_arakelov_entry (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    (p : ℤ) ^ (∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i) ∣ arakelovEvalMatrix A B j v a b := by
  simp only [arakelovEvalMatrix, arakelovBasisPoly, Matrix.of_apply, map_prod, map_mul, map_pow,
    eval_iterDoublingPoly_apply_padic]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  have hdvd : ∀ k : Fin 2, (p : ℤ) ^ iterGcdPadicVal A B p (v b) i ∣ (doublingXMap A B)^[i] (v b) k := by
    intro k
    have h1 : ((p ^ iterGcdPadicVal A B p (v b) i : ℕ) : ℤ) ∣
        (Int.gcd ((doublingXMap A B)^[i] (v b) 0) ((doublingXMap A B)^[i] (v b) 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    push_cast at h1
    fin_cases k
    · exact h1.trans (Int.gcd_dvd_left _ _)
    · exact h1.trans (Int.gcd_dvd_right _ _)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by omega
  calc (p : ℤ) ^ (3 * iterGcdPadicVal A B p (v b) i)
      = ((p : ℤ) ^ iterGcdPadicVal A B p (v b) i) ^ (a i : ℕ) *
          ((p : ℤ) ^ iterGcdPadicVal A B p (v b) i) ^ (3 - (a i : ℕ)) := by
        rw [← pow_add, ha, ← pow_mul, mul_comm]
    _ ∣ _ := mul_dvd_mul (pow_dvd_pow_of_dvd (hdvd 0) _) (pow_dvd_pow_of_dvd (hdvd 1) _)

private lemma prime_pow_double_sum_dvd_arakelov_det (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    (p : ℤ) ^ (∑ b, ∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i) ∣
      (arakelovEvalMatrix A B j v).det := by
  set M := arakelovEvalMatrix A B j v
  set c : (Fin j → Fin 4) → ℤ := fun b =>
    (p : ℤ) ^ (∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i)
  have hM : M = (Matrix.of fun a b => M a b / c b) * Matrix.diagonal c := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.of_apply]
    exact (Int.ediv_mul_cancel (prime_pow_sum_dvd_arakelov_entry A B p j v a b)).symm
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact Dvd.intro_left _ rfl

private theorem coprimeGcdToPadicDet_holds : CoprimeGcdToPadicDetProp := by
  intro hC A B hD p hp j m v hjm hvProp hDetProp
  have : Fact p.Prime := ⟨hp⟩
  have hValEq : ∑ b, ∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i ≤
      padicValInt p (arakelovEvalMatrix A B j v).det :=
    ((padicValInt_dvd_iff _ _).mp (prime_pow_double_sum_dvd_arakelov_det A B p j v)).resolve_left hDetProp
  calc _ ≤ ∑ b, ((∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i : ℕ) : ℝ) :=
        Finset.sum_le_sum fun b _ => iterGcdPadicVal_weighted_le_sum hC hD (v b) (hvProp b) hjm
    _ = ((∑ b, ∑ i : Fin j, 3 * iterGcdPadicVal A B p (v b) i : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast hValEq

variable {A B : ℤ}

private lemma cast_doublingXMap_rat_symm (A B : ℤ) (w : Fin 2 → ℤ) :
    (fun i ↦ ((doublingXMap A B w i : ℤ) : ℚ)) = doublingXMap A B (fun i ↦ (w i : ℚ)) := by
  ext i; fin_cases i <;> simp [doublingXMap]

private lemma doublingXMap_smul_generic {R : Type} [CommRing R] (A B : ℤ) (c : R) (w : Fin 2 → R) :
    doublingXMap A B (c • w) = c ^ 4 • doublingXMap A B w := by
  ext i; fin_cases i <;> simp [doublingXMap] <;> ring

private lemma doublingXMap_xRep_ne_zero (hF : DoublingXRepProp) (hD : negCubicDiscr A B ≠ 0)
    (Q : ShortPt A B) : doublingXMap A B Q.xRep ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hF A B hD Q
  intro h
  exact (2 • Q).xRep_ne_zero (by rw [ht, h, smul_zero])

private lemma exists_coprime_int_lift_xRep (P : ShortPt A B) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧
      ∃ s : ℚ, s ≠ 0 ∧ (fun i ↦ (v i : ℚ)) = s • P.xRep := by
  match P with
  | 0 =>
    exact ⟨![1, 0], by simpa using isCoprime_one_left, 1, one_ne_zero,
      by ext i; fin_cases i <;> simp⟩
  | .some x y h =>
    refine ⟨![x.num, x.den], ?_, x.den, by exact_mod_cast x.den_nz, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    · ext i; fin_cases i <;> simp [Rat.den_mul_eq_num]

private lemma exists_xRep_eq_pair_one {P : ShortPt A B} (hP : P ≠ 0) :
    ∃ x : ℚ, P.xRep = ![x, 1] := by
  match P with
  | 0 => exact absurd rfl hP
  | .some x y h => exact ⟨x, rfl⟩

private lemma norm_int_vec2_eq_max (w : Fin 2 → ℤ) : ‖w‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    fin_cases i <;> simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 1

private lemma naiveHeight_eq_log_norm_of_coprime_lift (P : ShortPt A B) (w : Fin 2 → ℤ)
    (hw : IsCoprime (w 0) (w 1)) (s : ℚ) (hs : s ≠ 0)
    (hws : (fun i ↦ (w i : ℚ)) = s • P.xRep) : P.naiveHeight = Real.log ‖w‖ := by
  have hg : Finset.univ.gcd w = 1 := by
    have hu : IsUnit (Finset.univ.gcd w) :=
      hw.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]
  have hsup : (⨆ i, |w i|) = max |w 0| |w 1| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
  rw [P.naiveHeight_eq_logHeight, ← logHeight_smul_eq_logHeight P.xRep hs, ← hws]
  have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  rw [show ((↑) : ℤ → ℚ) ∘ w = fun i ↦ (w i : ℚ) from rfl] at this
  rw [this, hsup, norm_int_vec2_eq_max]
  push_cast
  rfl

private lemma iterate_doubling_gcd_factorization (hD : negCubicDiscr A B ≠ 0) (hF : DoublingXRepProp)
    (hN : NonSingularCoprimeStepProp) (P : ShortPt A B) (v : Fin 2 → ℤ) (hvProp : IsCoprime (v 0) (v 1))
    (s : ℚ) (hs : s ≠ 0) (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    ∃ g : ℤ, ∃ w : Fin 2 → ℤ, (doublingXMap A B)^[m] v = g • w ∧ g ≠ 0 ∧ IsCoprime (w 0) (w 1) ∧
      (∃ r : ℚ, r ≠ 0 ∧ (fun i ↦ (w i : ℚ)) = r • ((2 ^ m) • P).xRep) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ HasSingularModPReduction p ((2 ^ i) • P)) → ¬ (p : ℤ) ∣ g := by
  induction m with
  | zero =>
    refine ⟨1, v, by simp, one_ne_zero, hvProp, ⟨s, hs, by simpa using hvs⟩, fun p hp _ _ h ↦ ?_⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    obtain ⟨g, w, hEvalEqZero, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := ih
    obtain ⟨t, ht, hTwoSmulXRep⟩ := hF A B hD ((2 ^ m) • P)
    have hcast : ∀ i, ((doublingXMap A B w i : ℤ) : ℚ) = r ^ 4 * doublingXMap A B ((2 ^ m) • P).xRep i := by
      intro i
      have := congrFun (cast_doublingXMap_rat_symm A B w) i
      rw [this, hwr, doublingXMap_smul_generic, Pi.smul_apply, smul_eq_mul]
    have hu : doublingXMap A B w ≠ 0 := by
      intro h0
      apply doublingXMap_xRep_ne_zero hF hD ((2 ^ m) • P)
      ext i
      have := hcast i
      rw [h0] at this
      simpa [pow_ne_zero 4 hr] using this.symm
    set u := doublingXMap A B w with huDef
    have hpos : 0 < Int.gcd (u 0) (u 1) := by
      rw [Int.gcd_pos_iff]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hu
      ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    set h := Int.gcd (u 0) (u 1) with hh
    have hdvd : ∀ i, (h : ℤ) ∣ u i := by
      intro i; fin_cases i
      · exact Int.gcd_dvd_left ..
      · exact Int.gcd_dvd_right ..
    have hGcdRatNe : (h : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨g ^ 4 * h, fun i ↦ u i / h, ?_,
      mul_ne_zero (pow_ne_zero _ hg0) (by exact_mod_cast hpos.ne'), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hEvalEqZero, doublingXMap_smul_generic]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Int.mul_ediv_cancel' (hdvd i)]
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hpos)
    · refine ⟨(h : ℚ)⁻¹ * r ^ 4 * t⁻¹, by simp [hGcdRatNe, hr, ht], ?_⟩
      have h2 : (2 ^ (m + 1)) • P = 2 • (2 ^ m) • P := by rw [pow_succ', mul_smul]
      rw [h2, hTwoSmulXRep]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_div (hdvd i) hGcdRatNe, hcast i, Int.cast_natCast]
      field_simp
    · intro p hp hpGe5 hNotSing hpg
      have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpPrimeInt.dvd_or_dvd hpg with h1 | h1
      · exact hgp p hp hpGe5 hNotSing (hpPrimeInt.dvd_of_dvd_pow h1)
      · refine hN A B hD p hp hpGe5 ((2 ^ m) • P) (hNotSing m) (w 0) (w 1) hw ⟨r, ?_⟩ ?_
        · rw [← hwr]; ext i; fin_cases i <;> rfl
        · rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
          exact h1

private lemma iterate_doubling_norm_and_good_padic (hD : negCubicDiscr A B ≠ 0) (hF : DoublingXRepProp) (hN : NonSingularCoprimeStepProp)
    (P : ShortPt A B) (v : Fin 2 → ℤ) (hvProp : IsCoprime (v 0) (v 1)) (s : ℚ) (hs : s ≠ 0)
    (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    Int.gcd ((doublingXMap A B)^[m] v 0) ((doublingXMap A B)^[m] v 1) ≠ 0 ∧
    Real.log ‖(doublingXMap A B)^[m] v‖ =
      Real.log (Int.gcd ((doublingXMap A B)^[m] v 0) ((doublingXMap A B)^[m] v 1) : ℝ) +
        ((2 ^ m) • P).naiveHeight ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ HasSingularModPReduction p ((2 ^ i) • P)) →
      padicValNat p (Int.gcd ((doublingXMap A B)^[m] v 0) ((doublingXMap A B)^[m] v 1)) = 0 := by
  obtain ⟨g, w, hEvalEqZero, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := iterate_doubling_gcd_factorization hD hF hN P v hvProp s hs hvs m
  have hc : Int.gcd ((doublingXMap A B)^[m] v 0) ((doublingXMap A B)^[m] v 1) = g.natAbs := by
    rw [hEvalEqZero, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hw, mul_one]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  rw [hc]
  refine ⟨Int.natAbs_ne_zero.mpr hg0, ?_, fun p hp hpGe5 hNotSing ↦ padicValNat.eq_zero_of_not_dvd ?_⟩
  · rw [hEvalEqZero, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hg0) (norm_ne_zero_iff.mpr hw0),
      naiveHeight_eq_log_norm_of_coprime_lift _ w hw r hr hwr, Int.norm_eq_abs]
    simp
  · intro hdvd
    exact hgp p hp hpGe5 hNotSing (Int.natCast_dvd.mpr hdvd)

private lemma log_nat_eq_sum_padicValNat {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, p.Prime) :
    Real.log n = ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun p hpS ↦ by rw [Nat.factorization_def n (hp p hpS)]
  · intro p hpS hpn
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
      ⟨hp p hpS, hd, hn⟩)]
    simp

private lemma cast_binom_four_pow (j : ℕ) :
    ((4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 : ℕ) : ℝ) =
      (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 := by
  have hq : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hq]
  push_cast
  ring

private lemma log_two_le_logCurveHeight (A B : ℤ) : Real.log 2 ≤ logCurveHeight A B :=
  Real.log_le_log two_pos (le_max_right _ _)

private lemma log_four_mul_discr_le_eight_logCurveHeight (A B : ℤ) :
    Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ 8 * logCurveHeight A B := by
  set X : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 with hX
  have hJProp : logCurveHeight A B = Real.log X := rfl
  have h1 : |(A : ℝ) ^ 3| ≤ X := by
    rw [abs_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_max_right _ _
  have hM : ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ 2 ^ 7 * X := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [negCubicDiscr]
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B : ℝ)]
  rcases eq_or_ne (4 * negCubicDiscr A B).natAbs 0 with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have := log_two_le_logCurveHeight A B
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hpos : (0 : ℝ) < (4 * negCubicDiscr A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ Real.log (2 ^ 7 * X) := Real.log_le_log hpos hM
    _ = 7 * Real.log 2 + logCurveHeight A B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hJProp]; push_cast; ring
    _ ≤ 8 * logCurveHeight A B := by linarith [log_two_le_logCurveHeight A B]

private lemma log_factorial_four_pow_le (A B : ℤ) (j : ℕ) :
    Real.log ((4 ^ j).factorial : ℝ) ≤ 2 * 4 ^ j * j * logCurveHeight A B := by
  have hf : ((4 ^ j).factorial : ℝ) ≤ ((4 : ℝ) ^ j) ^ (4 ^ j) := by
    exact_mod_cast Nat.factorial_le_pow (4 ^ j)
  have hpos : (0 : ℝ) < (4 ^ j).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hJProp := log_two_le_logCurveHeight A B
  calc Real.log ((4 ^ j).factorial : ℝ) ≤ Real.log (((4 : ℝ) ^ j) ^ (4 ^ j)) :=
        Real.log_le_log hpos hf
    _ = 4 ^ j * j * (2 * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow, h4]; push_cast; ring
    _ ≤ 4 ^ j * j * (2 * logCurveHeight A B) := by gcongr
    _ = 2 * 4 ^ j * j * logCurveHeight A B := by ring

private theorem arakelovSynthesis_holds : ArakelovSynthesisProp := by
  intro hC hF _ hU hL hNZ hDiv hN
  obtain ⟨C, hLogDetBound⟩ := hU
  refine ⟨26 + 3 * C, fun A B hD j hj P hP hinj T hT ↦ ?_⟩
  choose v hvCoprime s hs hvs using fun b ↦ exists_coprime_int_lift_xRep (P b)
  have hvNeZero : ∀ b, v b ≠ 0 := fun b h0 ↦ not_isCoprime_zero_zero (by simpa [h0] using hvCoprime b)
  have hnp : ∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1 := by
    intro b b' hbb' heq
    apply hbb'
    apply hinj
    obtain ⟨x, hx⟩ := exists_xRep_eq_pair_one (hP b)
    obtain ⟨x', hx'⟩ := exists_xRep_eq_pair_one (hP b')
    have e0 := congrFun (hvs b) 0
    have e1 := congrFun (hvs b) 1
    have e0' := congrFun (hvs b') 0
    have e1' := congrFun (hvs b') 1
    simp only [hx, hx', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one] at e0 e1 e0' e1'
    have hq : ((v b 0 * v b' 1 : ℤ) : ℚ) = ((v b' 0 * v b 1 : ℤ) : ℚ) := by rw [heq]
    push_cast at hq
    rw [e0, e1, e0', e1'] at hq
    have hxx : x = x' :=
      mul_left_cancel₀ (mul_ne_zero (hs b) (hs b')) (by linear_combination hq)
    change (P b).xRep = (P b').xRep
    rw [hx, hx', hxx]
  have key : ∀ m, j ≤ m →
      ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
        Real.log ((4 ^ j).factorial : ℝ) +
          3 * j * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) +
          3 * j * 4 ^ j * C * logCurveHeight A B +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) := by
    intro m hjm
    have hcf := fun b ↦ iterate_doubling_norm_and_good_padic hD hF hN (P b) (v b) (hvCoprime b) (s b) (hs b) (hvs b) m
    set c : (Fin j → Fin 4) → ℕ :=
      fun b ↦ Int.gcd ((doublingXMap A B)^[m] (v b) 0) ((doublingXMap A B)^[m] (v b) 1) with hc
    have hDetProp := hNZ A B hD j v hvNeZero hnp
    have hUpper := hLogDetBound A B hD j m v hjm hvNeZero
    have hLower := fun p hp ↦ hL A B hD p hp j m v hjm hvCoprime hDetProp
    set detVal := (arakelovEvalMatrix A B j v).det with hDetDef
    set α : ℝ := ((4 : ℝ) ^ j - 1) / 4 ^ m with hα
    set nn : ℝ := (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 with hnn
    set N := detVal.natAbs with hNdef
    set M := (4 * negCubicDiscr A B).natAbs with hMDef
    have hMNeZero : M ≠ 0 := by simp [M, hD]
    have hNonnegOrNe : N ≠ 0 := Int.natAbs_ne_zero.mpr hDetProp
    set S : Finset ℕ := N.primeFactors ∪ M.primeFactors ∪ T ∪
      Finset.univ.biUnion (fun b ↦ (c b).primeFactors) with hS
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ((h | h) | h) | ⟨b, h⟩
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
      · exact (hT p h).1
      · exact Nat.prime_of_mem_primeFactors h
    have hTS : T ⊆ S := fun p hp ↦ by simp [S, hp]
    have hLogN := log_nat_eq_sum_padicValNat hNonnegOrNe (fun p hp ↦ by simp [S, hp]) hSp
    have hLogM := log_nat_eq_sum_padicValNat hMNeZero (fun p hp ↦ by simp [S, hp]) hSp
    have hlc : ∀ b, Real.log (c b) = ∑ p ∈ S, (padicValNat p (c b) : ℝ) * Real.log p :=
      fun b ↦ log_nat_eq_sum_padicValNat (hcf b).1 (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩)) hSp
    have hcard : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by simp
    have hOrdLe : ∀ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) ≤ (padicValNat p N : ℝ) := by
      intro p hpS
      have hp := hSp p hpS
      have hM' : (0 : ℝ) ≤ 3 * j * 4 ^ j * (padicValNat p M : ℝ) := by positivity
      by_cases hpT : p ∈ T
      · obtain ⟨-, hpGe5, hpD, hNotSing⟩ := hT p hpT
        have hz : ∀ b, padicValNat p (c b) = 0 := fun b ↦ (hcf b).2.2 p hp hpGe5 (hNotSing b)
        have hDvdProp := hDiv A B hD p hp hpGe5 hpD j hj v
        have := Fact.mk hp
        have he : 4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 ≤ padicValNat p N := by
          rw [← padicValNat_dvd_iff_le hNonnegOrNe]
          have := Int.natAbs_dvd_natAbs.mpr hDvdProp
          simpa [Int.natAbs_pow] using this
        have hCastValLe : nn ≤ (padicValNat p N : ℝ) := by
          rw [hnn, ← cast_binom_four_pow]; exact_mod_cast he
        simp only [hpT, ↓reduceIte, hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      · have h1 := hLower p hp
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h1
        simp only [hpT, ↓reduceIte, zero_add]
        have e1 : (padicValInt p detVal : ℝ) = padicValNat p N := rfl
        have e2 : (padicValInt p (4 * negCubicDiscr A B) : ℝ) = padicValNat p M := rfl
        rw [e1, e2] at h1
        push_cast at h1
        linarith
    have hLogPNonneg : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ ↦ Real.log_natCast_nonneg p
    have hsum := Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hOrdLe p hp) (hLogPNonneg p hp)
    have hSumE1 : ∑ p ∈ S, (if p ∈ T then nn else 0) * Real.log p = nn * ∑ p ∈ T, Real.log p := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.mul_sum]
    have E2 : ∑ p ∈ S, (∑ b, α * (padicValNat p (c b) : ℝ)) * Real.log p =
        ∑ b, α * Real.log (c b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlc b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have E3 : ∑ p ∈ S, (3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        3 * j * 4 ^ j * Real.log M := by
      rw [hLogM, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit : ∑ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        nn * ∑ p ∈ T, Real.log p + ∑ b, α * Real.log (c b) - 3 * j * 4 ^ j * Real.log M := by
      rw [← hSumE1, ← E2, ← E3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, ← hLogN] at hsum
    have hLogAbsDet : Real.log |(detVal : ℝ)| = Real.log N := by
      rw [hNdef, Nat.cast_natAbs, Int.cast_abs]
    have hArchSumExpand : ∑ b, (α * Real.log ‖(doublingXMap A B)^[m] (v b)‖ + 3 * j * C * logCurveHeight A B) =
        ∑ b, α * Real.log (c b) +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) +
          3 * j * 4 ^ j * C * logCurveHeight A B := by
      have hk : ∑ _b : Fin j → Fin 4, 3 * (j : ℝ) * C * logCurveHeight A B =
          3 * j * 4 ^ j * C * logCurveHeight A B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      rw [← hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hcf b).2.1, hα]
      ring
    rw [hLogAbsDet, hArchSumExpand] at hUpper
    linarith
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin 4))
    fun b _ ↦ (hC A B hD (P b)).const_mul ((4 : ℝ) ^ j - 1)
  have hfin := ge_of_tendsto (hlim.const_add (Real.log ((4 ^ j).factorial : ℝ) +
      3 * j * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) +
      3 * j * 4 ^ j * C * logCurveHeight A B)) (eventually_atTop.2 ⟨j, key⟩)
  rw [← Finset.mul_sum] at hfin
  have hM := log_four_mul_discr_le_eight_logCurveHeight A B
  have hM' : 3 * (j : ℝ) * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤
      3 * j * 4 ^ j * (8 * logCurveHeight A B) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have hFactLog := log_factorial_four_pow_le A B j
  linarith

private lemma doublingXMap_smul_rat (A B : ℤ) (t : ℚ) (v : Fin 2 → ℚ) :
    doublingXMap A B (t • v) = t ^ 4 • doublingXMap A B v := by
  ext i; fin_cases i <;> simp [doublingXMap] <;> ring

private lemma doublingXMap_cast_comm {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → ℤ) :
    doublingXMap A B (fun i ↦ (u i : R)) = fun i ↦ ((doublingXMap A B u i : ℤ) : R) := by
  ext i; fin_cases i <;> simp [doublingXMap]

private lemma cast_iSup_abs_eq_norm_vec2 (w : Fin 2 → ℤ) :
    (((⨆ i, |w i|) : ℤ) : ℝ) = ‖fun i ↦ (w i : ℝ)‖ := by
  have h1 : (⨆ i, |w i|) = max |w 0| |w 1| := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact Finite.le_ciSup_of_le 0 le_rfl
    · exact Finite.le_ciSup_of_le 1 le_rfl
  have h2 : ‖fun i ↦ (w i : ℝ)‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 1
  rw [h1, h2]
  push_cast
  rfl

private lemma logHeight_int_vec2_eq_sub_gcd (u : Fin 2 → ℤ) (hu : Int.gcd (u 0) (u 1) ≠ 0) :
    logHeight (fun i ↦ (u i : ℚ)) =
      Real.log ‖fun i ↦ (u i : ℝ)‖ - Real.log (Int.gcd (u 0) (u 1)) := by
  set g := Int.gcd (u 0) (u 1)
  have hGPos : 0 < g := Nat.pos_of_ne_zero hu
  set w : Fin 2 → ℤ := fun i ↦ u i / g
  have huw : ∀ i, u i = g * w i := by
    intro i; fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hw1 : Int.gcd (w 0) (w 1) = 1 := Int.gcd_div_gcd_div_gcd hGPos
  have hUnivGcdOne : Finset.univ.gcd w = 1 := by
    have : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    simp only [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [(normalize_associated (w 1)).gcd_eq_right (w 0), ← Int.coe_gcd, hw1, Nat.cast_one]
  have hwne : (fun i ↦ (w i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hw1
    simp at hw1
  have hq : (fun i ↦ (u i : ℚ)) = (g : ℚ) • fun i ↦ (w i : ℚ) := by
    ext i; simp [huw i]
  have hr : (fun i ↦ (u i : ℝ)) = (g : ℝ) • fun i ↦ (w i : ℝ) := by
    ext i; simp [huw i]
  have hg0 : (g : ℚ) ≠ 0 := by positivity
  rw [hq, logHeight_smul_eq_logHeight _ hg0,
    show (fun i ↦ (w i : ℚ)) = ((↑) : ℤ → ℚ) ∘ w from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hUnivGcdOne, cast_iSup_abs_eq_norm_vec2, hr, norm_smul,
    Real.norm_natCast, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hwne)]
  ring

private lemma exists_coprime_xRep_decomp {A B : ℤ} (P : ShortPt A B) :
    ∃ (u : Fin 2 → ℤ) (t : ℚ), t ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧
      P.xRep = t • fun i ↦ (u i : ℚ) := by
  cases P with
  | zero =>
    refine ⟨![1, 0], 1, one_ne_zero, by simpa using isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    refine ⟨![x.num, x.den], (x.den : ℚ)⁻¹, by simp [x.den_nz], ?_, ?_⟩
    · simpa using Rat.isCoprime_num_den x
    · ext i; fin_cases i
      · simp [Point.xRep, inv_mul_eq_div, Rat.num_div_den]
      · simp [Point.xRep, x.den_nz]

private lemma log_divisor_four_discr_bounds {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) {g : ℕ}
    (hg : (g : ℤ) ∣ 4 * negCubicDiscr A B) :
    0 ≤ Real.log g ∧ Real.log g ≤ 8 * logCurveHeight A B := by
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hACubeLeM : |(A : ℝ) ^ 3| ≤ M := by
    rw [abs_pow]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hBSqLeM : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hJProp : logCurveHeight A B = Real.log M := rfl
  have hLogTwoLe : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have hLogTwoPow7 : Real.log ((2 : ℝ) ^ 7) = 7 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have hLog124Le : Real.log 124 ≤ 7 * Real.log 2 := by
    rw [← hLogTwoPow7]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hFourDiscrNe : 4 * negCubicDiscr A B ≠ 0 := mul_ne_zero (by norm_num) hD
  have hGLeNatAbs : g ≤ (4 * negCubicDiscr A B).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hFourDiscrNe) (Int.ofNat_dvd_left.mp hg)
  have hCastGLe : (g : ℝ) ≤ |((4 * negCubicDiscr A B : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hGLeNatAbs
  have hFourDiscrLe : |((4 * negCubicDiscr A B : ℤ) : ℝ)| ≤ 124 * M := by
    have h3 := abs_le.mp hACubeLeM
    have hB0 : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le]
    simp only [negCubicDiscr]
    push_cast
    constructor <;> nlinarith
  refine ⟨Real.log_natCast_nonneg g, ?_⟩
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, hJProp]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have hle : Real.log g ≤ Real.log (124 * M) :=
      Real.log_le_log (by exact_mod_cast hpos) (hCastGLe.trans hFourDiscrLe)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    rw [hJProp]
    linarith

private lemma naiveHeight_two_nsmul_sub_four_le (hF : DoublingXRepProp) (hCopGcd : DoublingCoprimeGcdProp) {C₀ : ℝ}
    (hC₀ : ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
      |Real.log ‖doublingXMap A B v‖ - 4 * Real.log ‖v‖| ≤ C₀ * logCurveHeight A B)
    {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) (P : ShortPt A B) :
    |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ (C₀ + 8) * logCurveHeight A B := by
  obtain ⟨u, t, ht, hcop, hP⟩ := exists_coprime_xRep_decomp P
  obtain ⟨s, hs, hTwoPXRep⟩ := hF A B hD P
  have hg1 : Int.gcd (u 0) (u 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hu : Int.gcd (u 0) (u 1) ≠ 0 := by omega
  have hgd : (Int.gcd (doublingXMap A B u 0) (doublingXMap A B u 1) : ℤ) ∣ 4 * negCubicDiscr A B := by
    have h := hCopGcd A B hD (u 0) (u 1) hcop
    have hu2 : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    rwa [hu2] at h
  have hg0 : Int.gcd (doublingXMap A B u 0) (doublingXMap A B u 1) ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hgd
    exact mul_ne_zero (by norm_num) hD hgd
  have hP' : P.naiveHeight = Real.log ‖fun i ↦ (u i : ℝ)‖ := by
    rw [Point.naiveHeight_eq_logHeight, hP, logHeight_smul_eq_logHeight _ ht,
      logHeight_int_vec2_eq_sub_gcd u hu, hg1, Nat.cast_one, Real.log_one, sub_zero]
  have hTwoPHeight : (2 • P).naiveHeight = Real.log ‖doublingXMap A B (fun i ↦ (u i : ℝ))‖ -
      Real.log (Int.gcd (doublingXMap A B u 0) (doublingXMap A B u 1)) := by
    rw [Point.naiveHeight_eq_logHeight, hTwoPXRep, logHeight_smul_eq_logHeight _ hs, hP, doublingXMap_smul_rat,
      logHeight_smul_eq_logHeight _ (pow_ne_zero 4 ht), doublingXMap_cast_comm,
      logHeight_int_vec2_eq_sub_gcd _ hg0, doublingXMap_cast_comm]
  have hvProp : (fun i ↦ (u i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hg1
    simp at hg1
  have hArchBounds := abs_le.mp (hC₀ A B hD _ hvProp)
  obtain ⟨hLogGNonneg, hLogGUpper⟩ := log_divisor_four_discr_bounds hD hgd
  rw [hTwoPHeight, hP', abs_le, add_mul]
  constructor <;> linarith

private theorem heightDiffSynthesis_holds : HeightDiffSynthesisProp := by
  intro hTendsto hF hCopGcd hArchStep
  obtain ⟨C₀, hC₀⟩ := hArchStep
  refine ⟨(C₀ + 8) / 3, fun A B hD P ↦ ?_⟩
  set K := (C₀ + 8) * logCurveHeight A B with hK
  have hStep : ∀ Q : ShortPt A B, |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ K :=
    fun Q ↦ naiveHeight_two_nsmul_sub_four_le hF hCopGcd hC₀ hD Q
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hStep 0)
  have hb : ∀ m : ℕ, |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| ≤
      K / 3 * (1 - 1 / 4 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hTwoPowSucc : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [pow_succ', mul_smul]
      have h4 : (0 : ℝ) < 4 ^ m := by positivity
      have hdiff : ((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
          ((2 ^ m) • P).naiveHeight / 4 ^ m =
          ((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
            4 ^ (m + 1) := by
        rw [hTwoPowSucc]; field_simp; ring
      have hq : |((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
          4 ^ (m + 1)| ≤ K / 4 ^ (m + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (m + 1))]
        exact div_le_div_of_nonneg_right (hStep _) (by positivity)
      calc |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) - P.naiveHeight|
          ≤ |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
              ((2 ^ m) • P).naiveHeight / 4 ^ m| +
            |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| := abs_sub_le _ _ _
        _ ≤ K / 4 ^ (m + 1) + K / 3 * (1 - 1 / 4 ^ m) := by rw [hdiff]; exact add_le_add hq ih
        _ = K / 3 * (1 - 1 / 4 ^ (m + 1)) := by rw [pow_succ]; field_simp; ring
  have ht : Tendsto (fun m : ℕ ↦ |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight|) atTop
      (𝓝 |canonicalHeightLim P - P.naiveHeight|) := ((hTendsto A B hD P).sub_const _).abs
  have hfin : |canonicalHeightLim P - P.naiveHeight| ≤ K / 3 :=
    le_of_tendsto' ht fun m ↦
      (hb m).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  rw [hK] at hfin
  linarith

/-! ## Exported Doubling, Height-Difference, and Arakelov Determinant Engine Theorems -/

/-- Explicit projective `x`-coordinate doubling formula on `shortWeierstrass A B`. -/
theorem shortWeierstrass_xRep_two_nsmul (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0)
    (P : (shortWeierstrass A B).toAffine.Point) :
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • doublingXMap A B P.xRep :=
  doublingXRep_holds A B hΔ P

/-- Uniform curve-height bound on the difference between canonical and naive heights on
`shortWeierstrass A B` (`y² = x³ + A x + B`). -/
theorem shortWeierstrass_canonicalHeight_sub_naiveHeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 →
      ∀ P : (shortWeierstrass A B).toAffine.Point,
        |ellipticCanonicalHeight (shortWeierstrass A B) P - P.naiveHeight| ≤
          C * logCurveHeight A B := by
  obtain ⟨C₀, hC₀⟩ := heightDiffSynthesis_holds tendstoCanonicalHeightLim_holds
    doublingXRep_holds doublingCoprimeGcd_holds archimedeanDoublingStep_holds
  refine ⟨max C₀ 1, by positivity, fun A B hΔ P => ?_⟩
  have hJ : 0 ≤ logCurveHeight A B :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
  rw [← (canonicalHeightLim_tendsto_and_eq hΔ P).2]
  exact (hC₀ A B hΔ P).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ)

/-- Arakelov `4^j × 4^j` evaluation-determinant bound summing `log p` over primes `p ≥ 5` of
bad reduction avoided by the `2`-power orbits of `4^j` points with distinct `x`-coordinates. -/
theorem shortWeierstrass_arakelov_bad_prime_bound :
    ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      ∀ P : (Fin j → Fin 4) → (shortWeierstrass A B).toAffine.Point, (∀ b, P b ≠ 0) →
        Function.Injective (fun b => (P b).xRep) →
        ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
            ∀ b (i : ℕ), ¬ HasSingularModPReduction p ((2 ^ i) • P b)) →
          ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
            ((4 ^ j : ℝ) - 1) * ∑ b, ellipticCanonicalHeight (shortWeierstrass A B) (P b) +
              C * 4 ^ j * j * logCurveHeight A B := by
  obtain ⟨C, hC⟩ := arakelovSynthesis_holds
    tendstoCanonicalHeightLim_holds
    doublingXRep_holds
    doublingCoprimeGcd_holds
    (archimedeanStepToLogDet_holds archimedeanDoublingStep_holds doublingCoprimeGcd_holds)
    (coprimeGcdToPadicDet_holds doublingCoprimeGcd_holds)
    (linIndepImpliesDetNeZero_holds arakelovBasisLinIndep_holds)
    badPrimeDetDivisibility_holds
    nonSingularCoprimeStep_holds
  refine ⟨C, fun A B hΔ j hj P hP hinj T hT => ?_⟩
  have h := hC A B hΔ j hj P hP hinj T hT
  have hsum : (∑ b, canonicalHeightLim (P b)) =
      ∑ b, ellipticCanonicalHeight (shortWeierstrass A B) (P b) :=
    Finset.sum_congr rfl fun b _ => (canonicalHeightLim_tendsto_and_eq hΔ (P b)).2
  rwa [hsum] at h

end TruthMines.Results.PlaneCubicCampana.WeierstrassFibre
