-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.
Portions of Sections 1 and 3–4 (local bad-reduction component bounds, Arakelov height patching,
and torsion order/cardinality bounds) are adapted from
`projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/` in
`https://github.com/AndrewVSutherland/alpoge-anon-claude`
(Copyright 2026 Levent Alpöge; Copyright 2026 Andrew V. Sutherland),
licensed under the Apache License, Version 2.0.

# Scaling-Minimal Hall Radical Bound, Lang's Canonical Height Lower Bound, and Uniform Torsion

This internal helper module combines `TruthMines.Core.NumberTheory.ABC` with local component-group
annihilation (`58!`) and `DoublingArakelovDeterminant` to formalize self-contained internal proofs
of two known diophantine inputs on short Weierstrass elliptic curves over `ℚ` required by
`UniformWeierstrassPoints.lean` (compare Mazur's uniform torsion theorem over `ℚ`, Hindry–Silverman
*Invent. Math.* 93 (1988) Corollary 4.2 combined with Szpiro's inequality, and the published
`LangSilvermanConjecture` and `TorsionConjecture` statements in
`AndrewVSutherland/alpoge-anon-claude`):

1. **Lang's Canonical Height Lower Bound on Scaling-Minimal Models**
   (`shortWeierstrass_canonicalHeight_lower_bound`):
   There exists an absolute constant `c > 0` such that for every scaling-minimal `(A, B) ∈ ℤ²`
   with `negCubicDiscr A B ≠ 0` and every non-torsion rational point `P` on `shortWeierstrass A B`,
   `c * logCurveHeight A B ≤ ellipticCanonicalHeight (shortWeierstrass A B) P`.
2. **Curve-Uniform Torsion Cardinality Bound**
   (`shortWeierstrass_torsion_card_bound`):
   There exists an absolute constant `N₀ ≥ 1` such that for every `(A, B) ∈ ℤ²` with
   `negCubicDiscr A B ≠ 0`, every finite set of torsion rational points on `shortWeierstrass A B`
   has cardinality at most `N₀`.
-/


module

public import TruthMines.Core.NumberTheory.ABC.Rational.ProbesGrouping
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TruthMines.Core.NumberTheory.ABC.Main
public import TruthMines.Results.PlaneCubicCampana.WeierstrassFibre.DoublingArakelovDeterminant

@[expose] public section

noncomputable section

open Real Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped WithZero BigOperators
open TruthMines.Core.NumberTheory

set_option linter.style.haveILetI false

namespace TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

private abbrev ShortPt (A B : ℤ) : Type :=
  (shortWeierstrass A B).toAffine.Point

private def IsScalingMinimalForall (A B : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

private lemma isScalingMinimal_iff_forall (A B : ℤ) :
    IsScalingMinimal A B ↔ IsScalingMinimalForall A B := by
  simp [IsScalingMinimal, IsScalingMinimalForall]

private def IsPadicIntegralRat (p : ℕ) (q : ℚ) : Prop :=
  0 ≤ padicValRat p q

private def IsPadicPosValRat (p : ℕ) (q : ℚ) : Prop :=
  q = 0 ∨ 0 < padicValRat p q

private def shortWeierstrassOver {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

private def HasSingularValReduction {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (shortWeierstrassOver A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

private def ValNonSingularSubgroupProp : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (shortWeierstrassOver A B).toAffine.Point,
      ¬ HasSingularValReduction v P → ¬ HasSingularValReduction v Q →
        ¬ HasSingularValReduction v (P - Q)

private def ValMultComponentFactorialProp : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (shortWeierstrassOver A B).toAffine.Point,
        ¬ HasSingularValReduction v ((n + 2).factorial • P)

private def SubgroupToMultComponentProp : Prop :=
  ValNonSingularSubgroupProp → ValMultComponentFactorialProp

private def ValAdditiveComponentTwelveProp : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (shortWeierstrassOver A B).toAffine.Point, ¬ HasSingularValReduction v ((12 : ℕ) • P)

private def SubgroupToAdditiveComponentProp : Prop :=
  ValNonSingularSubgroupProp → ValAdditiveComponentTwelveProp

private def ModPNonSingularSubgroupProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : ShortPt A B,
    ¬ HasSingularModPReduction p P → ¬ HasSingularModPReduction p Q →
      ¬ HasSingularModPReduction p (P - Q)

private def ModPMultComponentProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    ¬ (p : ℤ) ∣ A → ∀ P : ShortPt A B,
      ¬ HasSingularModPReduction p ((padicValInt p (negCubicDiscr A B) + 2).factorial • P)

private def ModPAdditiveComponentProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : ShortPt A B,
      ¬ HasSingularModPReduction p (12 • P)

private def ValToModPComponentProp : Prop :=
  ValNonSingularSubgroupProp → ValMultComponentFactorialProp → ValAdditiveComponentTwelveProp →
    ModPNonSingularSubgroupProp ∧ ModPMultComponentProp ∧ ModPAdditiveComponentProp

private def weightedDiscrRadical (x k : ℤ) : ℕ :=
  ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

private def ScalingMinimalHallProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsScalingMinimalForall x y →
    max (max (|(x : ℝ)| ^ 3) ((y : ℝ) ^ 2)) 1 ≤ C * (weightedDiscrRadical x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + ε)

private def moderateBadPrimes (A B : ℤ) : Finset ℕ :=
  (negCubicDiscr A B).natAbs.primeFactors.filter fun p =>
    5 ≤ p ∧ padicValInt p (negCubicDiscr A B) ≤ 56

private def ModerateBadPrimesLogLowerProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimalForall A B →
    logCurveHeight A B / 20 - C ≤ ∑ p ∈ moderateBadPrimes A B, Real.log p

private def HallToModerateBadPrimesProp : Prop :=
  ScalingMinimalHallProp → ModerateBadPrimesLogLowerProp

private def canonicalHeightFn {A B : ℤ} (P : ShortPt A B) : ℝ :=
  ellipticCanonicalHeight (shortWeierstrass A B) P

private def CanonicalHeightZsmulProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (P : ShortPt A B) (n : ℤ),
    canonicalHeightFn (n • P) = (n : ℝ) ^ 2 * canonicalHeightFn P

private def ArakelovBadPrimeSumProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortPt A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ HasSingularModPReduction p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonicalHeightFn (P b) + C * 4 ^ j * j * logCurveHeight A B

private def LargeCurveCanonicalLowerProp : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimalForall A B →
    J₀ ≤ logCurveHeight A B → ∀ P : ShortPt A B, ¬ IsOfFinAddOrder P →
      c * logCurveHeight A B ≤ canonicalHeightFn P

private def LargeCurveSynthesisProp : Prop :=
  CanonicalHeightZsmulProp → ArakelovBadPrimeSumProp → ModPNonSingularSubgroupProp →
    ModPMultComponentProp → ModPAdditiveComponentProp → ModerateBadPrimesLogLowerProp →
    LargeCurveCanonicalLowerProp

private def CanonicalHeightNonnegSourceProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonicalHeightFn P))

private def CanonicalNaiveDiffProp : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    |canonicalHeightFn P - P.naiveHeight| ≤ C * logCurveHeight A B

private def CanonicalHeightZeroTorsionProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    canonicalHeightFn P = 0 ↔ IsOfFinAddOrder P

private def UniformCanonicalLowerForallProp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimalForall A B →
    ∀ P : ShortPt A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ canonicalHeightFn P

private def SmallCurveNorthcottPatchProp : Prop :=
  CanonicalHeightNonnegSourceProp → CanonicalNaiveDiffProp → CanonicalHeightZeroTorsionProp →
    LargeCurveCanonicalLowerProp → UniformCanonicalLowerForallProp

private def MinimalTorsionOrderBoundProp : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimalForall A B →
    ∀ P : ShortPt A B, IsOfFinAddOrder P → addOrderOf P ≤ N

private def MinimalTorsionSynthesisProp : Prop :=
  CanonicalHeightZeroTorsionProp → ArakelovBadPrimeSumProp → ModPNonSingularSubgroupProp →
    ModPMultComponentProp → ModPAdditiveComponentProp → ModerateBadPrimesLogLowerProp →
    CanonicalNaiveDiffProp → MinimalTorsionOrderBoundProp

private def GeneralTorsionOrderBoundProp : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

private def DoublingXRepProp : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortPt A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • doublingXMap A B P.xRep

private def UniformTorsionCardBoundProp : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ s : Finset (ShortPt A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

private def OrderToCardTorsionProp : Prop :=
  DoublingXRepProp → GeneralTorsionOrderBoundProp → UniformTorsionCardBoundProp


/-! ## Section 1: Local Valuation Bad-Reduction Subgroup and Bounded Component Annihilation (`58!`) -/


variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰}

private lemma val_lt_one_of_sq_lt_one {y : K} (h : v (y ^ 2) < 1) : v y < 1 := by
  by_contra hy
  push Not at hy
  rw [map_pow] at h
  exact absurd (one_le_pow₀ hy) (not_le.mpr h)

private lemma one_le_val_sub_of_singular_and_nonsingular {A B x y x₃ y₃ : K} (h3 : v 3 = 1) (hA : v A ≤ 1)
    (e : y ^ 2 = x ^ 3 + A * x + B) (e₃ : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B)
    (hx₃ : v x₃ ≤ 1) (hy3Lt : v y₃ < 1) (hd₃ : v (3 * x₃ ^ 2 + A) < 1)
    (n : ¬ (v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1)) : 1 ≤ v (x₃ - x) := by
  by_contra hlt
  push Not at hlt
  have hx : v x ≤ 1 := by
    have : x = x₃ - (x₃ - x) := by ring
    rw [this]
    exact v.map_sub_le hx₃ hlt.le
  have hq : v (x ^ 2 + x * x₃ + x₃ ^ 2 + A) ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) hA
    · rw [map_pow]; exact pow_le_one₀ zero_le hx
    · rw [map_mul]; exact mul_le_one' hx hx₃
    · rw [map_pow]; exact pow_le_one₀ zero_le hx₃
  have hy : v y < 1 := by
    apply val_lt_one_of_sq_lt_one
    have : y ^ 2 = y₃ ^ 2 + -((x₃ - x) * (x ^ 2 + x * x₃ + x₃ ^ 2 + A)) := by
      linear_combination e - e₃
    rw [this]
    refine v.map_add_lt ?_ ?_
    · rw [map_pow]; exact pow_lt_one₀ zero_le hy3Lt two_ne_zero
    · rw [Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hlt
  have hd : v (3 * x ^ 2 + A) < 1 := by
    have : 3 * x ^ 2 + A = (3 * x₃ ^ 2 + A) + -(3 * (x₃ - x) * (x + x₃)) := by ring
    rw [this]
    refine v.map_add_lt hd₃ ?_
    rw [Valuation.map_neg, map_mul, map_mul, h3, one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v.map_add_le hx hx₃)) hlt
  exact n ⟨hx, hy, hd⟩

private lemma nonsingular_chord_add_aux {A B x₁ y₁ x₂ y₂ x₃ y₃ ℓ : K} (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hA : v A ≤ 1) (e₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (e₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (e₃ : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B) (hs : ℓ ^ 2 = x₁ + x₂ + x₃)
    (ht : 3 * x₃ ^ 2 + A - 2 * ℓ * y₃ = (x₃ - x₁) * (x₃ - x₂))
    (n₁ : ¬ (v x₁ ≤ 1 ∧ v y₁ < 1 ∧ v (3 * x₁ ^ 2 + A) < 1))
    (n₂ : ¬ (v x₂ ≤ 1 ∧ v y₂ < 1 ∧ v (3 * x₂ ^ 2 + A) < 1)) :
    ¬ (v x₃ ≤ 1 ∧ v y₃ < 1 ∧ v (3 * x₃ ^ 2 + A) < 1) := by
  rintro ⟨hx₃, hy3Lt, hd₃⟩
  have ha := one_le_val_sub_of_singular_and_nonsingular h3 hA e₁ e₃ hx₃ hy3Lt hd₃ n₁
  have hb := one_le_val_sub_of_singular_and_nonsingular h3 hA e₂ e₃ hx₃ hy3Lt hd₃ n₂
  set p := v (x₃ - x₁) * v (x₃ - x₂)
  have hp1 : 1 ≤ p := one_le_mul ha hb
  have hℓ : v ℓ ^ 2 ≤ p := by
    have : ℓ ^ 2 = 3 * x₃ + -(x₃ - x₁) + -(x₃ - x₂) := by rw [hs]; ring
    rw [← map_pow, this]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [map_mul, h3, one_mul]; exact hx₃.trans hp1
    · rw [Valuation.map_neg]; exact le_mul_of_one_le_right' hb
    · rw [Valuation.map_neg]; exact le_mul_of_one_le_left' ha
  have hpy : p ≤ v ℓ * v y₃ := by
    by_contra hlt
    push Not at hlt
    have : v ((x₃ - x₁) * (x₃ - x₂)) < p := by
      rw [← ht]
      refine v.map_sub_lt (hd₃.trans_le hp1) ?_
      rw [map_mul, map_mul, h2, one_mul]
      exact hlt
    rw [map_mul] at this
    exact lt_irrefl _ this
  have hsq : p * p ≤ p * v y₃ ^ 2 := by
    calc p * p ≤ (v ℓ * v y₃) * (v ℓ * v y₃) := mul_le_mul' hpy hpy
      _ = v ℓ ^ 2 * v y₃ ^ 2 := by rw [← mul_pow, sq]
      _ ≤ p * v y₃ ^ 2 := mul_le_mul' hℓ le_rfl
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h1 : p ≤ v y₃ ^ 2 := (mul_le_mul_iff_right₀ hp0).mp hsq
  exact absurd (hp1.trans h1) (not_le.mpr (pow_lt_one₀ zero_le hy3Lt two_ne_zero))

private lemma not_singularVal_neg {A B : K} {P : (shortWeierstrassOver A B).toAffine.Point}
    (hP : ¬ HasSingularValReduction v P) : ¬ HasSingularValReduction v (-P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP
  · rw [Point.neg_some]
    simpa [HasSingularValReduction, shortWeierstrassOver, Valuation.map_neg] using hP

private lemma not_singularVal_add [DecidableEq K] {A B : K} (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hA : v A ≤ 1) {P Q : (shortWeierstrassOver A B).toAffine.Point} (hP : ¬ HasSingularValReduction v P)
    (hQ : ¬ HasSingularValReduction v Q) : ¬ HasSingularValReduction v (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change ¬ HasSingularValReduction v (0 + _)
    rwa [zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change ¬ HasSingularValReduction v (_ + 0)
    rwa [add_zero]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassOver A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact id
  rw [Point.add_some hxy]
  have hd := congrArg (Polynomial.eval ((shortWeierstrassOver A B).toAffine.addX x₁ x₂
    ((shortWeierstrassOver A B).toAffine.slope x₁ x₂ y₁ y₂)))
    (derivative_addPolynomial_slope h₁.1 h₂.1 hxy)
  have e₃ := equation_negAdd h₁.1 h₂.1 hxy
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [addPolynomial_eq] at hd
  rw [equation_iff] at e₁ e₂ e₃
  simp only [HasSingularValReduction] at hP hQ ⊢
  generalize (shortWeierstrassOver A B).toAffine.slope x₁ x₂ y₁ y₂ = ℓ at hd e₃ ⊢
  simp only [addY, negY, negAddY, addX, shortWeierstrassOver, zero_mul, sub_zero,
    add_zero, Valuation.map_neg] at e₁ e₂ e₃ ⊢
  simp [Cubic.toPoly, shortWeierstrassOver, derivative_pow] at hd
  exact nonsingular_chord_add_aux (ℓ := ℓ) h2 h3 hA e₁ e₂ e₃ (by ring) (by linear_combination -hd)
    hP hQ

private theorem valNonSingularSubgroup_holds : ValNonSingularSubgroupProp := by
  intro K _ _ v A B h2 h3 hA _ P Q hP hQ
  rw [sub_eq_add_neg]
  exact not_singularVal_add h2 h3 hA hP (not_singularVal_neg hQ)

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {A B : K}

private lemma val_mul_three_lt_sq {a b c w : ℤᵐ⁰} (ha : a ≤ w) (hb : b ≤ w) (hc : c < 1) (hw : 0 < w) :
    a * b * c < w ^ 2 :=
  calc a * b * c ≤ w * w * c := mul_le_mul_of_nonneg_right (mul_le_mul' ha hb) zero_le
    _ < w * w * 1 := mul_lt_mul_of_pos_left hc (mul_pos hw hw)
    _ = w ^ 2 := by rw [mul_one, sq]

private lemma neg_discr_singular_expansion {x y : K} (h : y ^ 2 = x ^ 3 + A * x + B) :
    -(4 * A ^ 3 + 27 * B ^ 2) = (3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
      (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) := by
  have hB : B = y ^ 2 - x ^ 3 - A * x := by linear_combination -h
  subst hB
  ring

private def IsValSingularAffinePair (v : Valuation K ℤᵐ⁰) (A B x y : K) : Prop :=
  y ^ 2 = x ^ 3 + A * x + B ∧ v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

private def singularDepth (v : Valuation K ℤᵐ⁰) (A x y : K) : ℤᵐ⁰ := max (v (3 * x ^ 2 + A)) (v y)

private lemma val_four_eighteen_twentyseven_eq_one (h2 : v 2 = 1) (h3 : v 3 = 1) : v 4 = 1 ∧ v 18 = 1 ∧ v 27 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  · rw [show (18 : K) = 2 * 3 * 3 by norm_num, map_mul, map_mul, h2, h3, one_mul, one_mul]
  · rw [show (27 : K) = 3 * 3 * 3 by norm_num, map_mul, map_mul, h3, one_mul, one_mul]

private lemma val_x_eq_one_of_mult_singular (h3 : v 3 = 1) (hA : v A = 1) {x y : K} (hs : IsValSingularAffinePair v A B x y) :
    v x = 1 := by
  obtain ⟨-, hx, -, hb⟩ := hs
  refine le_antisymm hx (not_lt.1 fun hlt => ?_)
  have h1 : v (3 * x ^ 2) < v A := by
    rw [map_mul, map_pow, h3, one_mul, hA]
    exact pow_lt_one₀ zero_le hlt two_ne_zero
  rw [Valuation.map_add_eq_of_lt_right v h1, hA] at hb
  exact lt_irrefl _ hb

private lemma val_two_A_x_add_three_B_lt_one (h3 : v 3 = 1) {x y : K} (hs : IsValSingularAffinePair v A B x y) :
    v (2 * A * x + 3 * B) < 1 := by
  obtain ⟨he, hx, hy, hb⟩ := hs
  have e : 2 * A * x + 3 * B = 3 * y ^ 2 - x * (3 * x ^ 2 + A) := by linear_combination -3 * he
  rw [e]
  refine Valuation.map_sub_lt v ?_ ?_
  · rw [map_mul, map_pow, h3, one_mul]
    exact pow_lt_one₀ zero_le hy two_ne_zero
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt hb

private lemma val_x_sub_lt_one_of_mult_singular (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : IsValSingularAffinePair v A B x₁ y₁) (hs₂ : IsValSingularAffinePair v A B x₂ y₂) : v (x₁ - x₂) < 1 := by
  have e : 2 * A * (x₁ - x₂) = (2 * A * x₁ + 3 * B) - (2 * A * x₂ + 3 * B) := by ring
  have h := Valuation.map_sub_lt v (val_two_A_x_add_three_B_lt_one h3 hs₁) (val_two_A_x_add_three_B_lt_one h3 hs₂)
  rwa [← e, map_mul, map_mul, h2, hA, one_mul, one_mul] at h

private lemma singularDepth_pos_and_sq_bounds (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : IsValSingularAffinePair v A B x y) :
    0 < singularDepth v A x y ∧ singularDepth v A x y < 1 ∧ v (4 * A ^ 3 + 27 * B ^ 2) ≤ singularDepth v A x y ^ 2 ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 ↔
        v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) < singularDepth v A x y ^ 2) := by
  have hx1 := val_x_eq_one_of_mult_singular h3 hA hs
  obtain ⟨he, -, hy, hb⟩ := hs
  set w := singularDepth v A x y with hw
  have hbw : v (3 * x ^ 2 + A) ≤ w := le_max_left _ _
  have hyw : v y ≤ w := le_max_right _ _
  have hw1 : w < 1 := max_lt hb hy
  obtain ⟨h4, h18Eq1, h27Eq1⟩ := val_four_eighteen_twentyseven_eq_one (v := v) h2 h3
  have hQ : v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2)) =
      v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) := by
    rw [map_mul, map_pow, map_mul, h3, hx1, one_mul, one_pow, one_mul]
  have hQuadLeSq : v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) ≤ w ^ 2 := by
    refine Valuation.map_sub_le v ?_ ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hbw 2
    · rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
      exact pow_le_pow_left₀ zero_le hyw 2
  have hR : ∀ g : ℤᵐ⁰, w ^ 3 ≤ g →
      v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) ≤ g := by
    intro g hw3LeG
    refine Valuation.map_sub_le v (Valuation.map_sub_le v ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h18Eq1, h3, hx1, one_mul, one_mul, one_mul]
      refine le_trans ?_ hw3LeG
      rw [pow_succ' w 2]
      exact mul_le_mul' hbw (pow_le_pow_left₀ zero_le hyw 2)
    · rw [map_mul, map_pow, h4, one_mul]
      exact (pow_le_pow_left₀ zero_le hbw 3).trans hw3LeG
    · rw [map_mul, map_pow, h27Eq1, one_mul]
      exact (pow_le_pow_left₀ zero_le hyw 4).trans
        ((pow_le_pow_of_le_one zero_le hw1.le (by norm_num)).trans hw3LeG)
  have hDe : v (4 * A ^ 3 + 27 * B ^ 2) =
      v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
        (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)) := by
    rw [← neg_discr_singular_expansion he, Valuation.map_neg]
  have hDw : v (4 * A ^ 3 + 27 * B ^ 2) ≤ w ^ 2 := by
    rw [hDe]
    exact Valuation.map_add_le v (hQ ▸ hQuadLeSq)
      (hR _ (pow_le_pow_of_le_one zero_le hw1.le (by norm_num)))
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne zero_le fun h0 => hD (le_antisymm ?_ zero_le)
    rwa [← h0, zero_pow two_ne_zero] at hDw
  have hDepth : v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)
      < w ^ 2 := (hR _ le_rfl).trans_lt (pow_lt_pow_right_of_lt_one₀ hw0 hw1 (by norm_num))
  refine ⟨hw0, hw1, hDw, ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rw [← hQ, eq_sub_of_add_eq (neg_discr_singular_expansion he).symm]
    exact Valuation.map_sub_lt v (by rwa [Valuation.map_neg]) hDepth
  · rw [hDe]
    exact Valuation.map_add_lt v (hQ ▸ hlt) hDepth

private lemma deep_singular_slope_ratio_unit (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : IsValSingularAffinePair v A B x y)
    (hlt : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2) :
    v (3 * x ^ 2 + A) = singularDepth v A x y ∧ v y = singularDepth v A x y ∧
      v ((3 * x ^ 2 + A) / (2 * y)) = 1 ∧ v (((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 3 * x) < 1 ∧
      y ≠ 0 := by
  obtain ⟨hw0, -, -, hiff⟩ := singularDepth_pos_and_sq_bounds h2 h3 hA hD hs
  have hE := hiff.1 hlt
  have hx1 := val_x_eq_one_of_mult_singular h3 hA hs
  set w := singularDepth v A x y with hw
  have h4 := (val_four_eighteen_twentyseven_eq_one (v := v) h2 h3).1
  have hValYSq : v (4 * (3 * x) * y ^ 2) = v y ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
  have hValBSq : v ((3 * x ^ 2 + A) ^ 2) = v (3 * x ^ 2 + A) ^ 2 := map_pow _ _ _
  have heq : v (3 * x ^ 2 + A) = v y := by
    rcases lt_trichotomy (v (3 * x ^ 2 + A)) (v y) with h | h | h
    · exfalso
      have hwy : w = v y := max_eq_right h.le
      have hl : v ((3 * x ^ 2 + A) ^ 2) < v (4 * (3 * x) * y ^ 2) := by
        rw [hValBSq, hValYSq]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_right v hl, hValYSq, hwy] at hE
      exact lt_irrefl _ hE
    · exact h
    · exfalso
      have hwb : w = v (3 * x ^ 2 + A) := max_eq_left h.le
      have hl : v (4 * (3 * x) * y ^ 2) < v ((3 * x ^ 2 + A) ^ 2) := by
        rw [hValBSq, hValYSq]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_left v hl, hValBSq, hwb] at hE
      exact lt_irrefl _ hE
  have hbw : v (3 * x ^ 2 + A) = w := by rw [hw, singularDepth, heq, max_self]
  have hyw : v y = w := heq ▸ hbw
  have hy0 : y ≠ 0 := fun h => hw0.ne (by rw [← hyw, h, map_zero])
  refine ⟨hbw, hyw, ?_, ?_, hy0⟩
  · rw [map_div₀, map_mul, h2, one_mul, hbw, hyw, div_self hw0.ne']
  · have hTwoNeZero : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have e : ((3 * x ^ 2 + A) / (2 * y)) ^     2 - 3 * x =
        ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x)     * y ^ 2) / (2 * y) ^ 2 := by
      field_simp
      ring
    rw [e, map_div₀, map_pow, map_mul, h2,     one_mul, hyw]
    exact (div_lt_one₀ (pow_pos hw0 2)).2 hE

private lemma tangent_chord_quad_identities [DecidableEq K] {x₁ y₁ x₂ y₂ : K}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂)) {ℓ : K}
    (hℓ : ℓ = (shortWeierstrassOver A B).toAffine.slope x₁ x₂ y₁ y₂) :
    3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - (ℓ ^ 2 - x₁ - x₂)) ∧
      3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - (ℓ ^ 2 - x₁ - x₂)) := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ -y₂ := fun h => hxy ⟨rfl, h⟩
    have hValYSq : y₁ = y₂ := by
      have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.1 hm with h | h
      · linear_combination h
      · exact absurd (by linear_combination h) hy
    subst hValYSq
    have hy0 : y₁ ≠ 0 := fun h => hy (by rw [h, neg_zero])
    have hneg : (shortWeierstrassOver A B).toAffine.negY x₁ y₁ = -y₁ := by
      simp [Affine.negY, shortWeierstrassOver]
    have hTwoNeZero : (2 : K) ≠ 0 := fun h => hy (by linear_combination y₁ * h)
    have hSlopeEq : ℓ = (3 * x₁ ^ 2 + A) / (2 * y₁) := by
      rw [hℓ, Affine.slope_of_Y_ne rfl (by rw [hneg]; exact hy), hneg]
      congr 1
      · simp [shortWeierstrassOver]
      · ring
    subst hSlopeEq
    constructor <;>
    · rw [sub_self, zero_mul]
      field_simp
      ring
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [Affine.slope_of_X_ne hx] at hℓ
    subst hℓ
    constructor
    · field_simp
      linear_combination h₂ - h₁
    · field_simp
      linear_combination (x₁ - x₂) * (h₂ - h₁)

private lemma no_equal_depth_sum_singular (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : K}
    (hs₁ : IsValSingularAffinePair v A B x₁ y₁) (hs₂ : IsValSingularAffinePair v A B x₂ y₂) (hs₃ : IsValSingularAffinePair v A B x₃ y₃)
    (hx₃ : x₁ + x₂ + x₃ = ℓ ^ 2)
    (hl₁ : 3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - x₃))
    (hl₂ : 3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - x₃))
    (hw : singularDepth v A x₂ y₂ = singularDepth v A x₁ y₁)
    (hDepthCase : v (4 * A ^ 3 + 27 * B ^ 2) = singularDepth v A x₁ y₁ ^ 2 ∨
      (v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₁ y₁ ^ 2 ∧
        v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1)) : False := by
  obtain ⟨hw0, -, -, hiff⟩ := singularDepth_pos_and_sq_bounds h2 h3 hA hD hs₁
  have hx1 := val_x_eq_one_of_mult_singular h3 hA hs₁
  have h12 := val_x_sub_lt_one_of_mult_singular h2 h3 hA hs₁ hs₂
  have h13 := val_x_sub_lt_one_of_mult_singular h2 h3 hA hs₁ hs₃
  have h23 := val_x_sub_lt_one_of_mult_singular h2 h3 hA hs₂ hs₃
  have hB2LeW : v (3 * x₂ ^ 2 + A) ≤ singularDepth v A x₁ y₁ := hw ▸ le_max_left _ _
  have hY2LeW : v y₂ ≤ singularDepth v A x₁ y₁ := hw ▸ le_max_right _ _
  set w := singularDepth v A x₁ y₁ with hwDef
  have hB1LeW : v (3 * x₁ ^ 2 + A) ≤ w := le_max_left _ _
  have hY1LeW : v y₁ ≤ w := le_max_right _ _
  have hl : v ℓ ≤ 1 := by
    have hValSlopeBound : v (ℓ ^ 2) ≤ 1 := by
      rw [← hx₃]
      exact Valuation.map_add_le v (Valuation.map_add_le v hs₁.2.1 hs₂.2.1) hs₃.2.1
    rw [map_pow] at hValSlopeBound
    exact not_lt.1 fun h => not_lt.2 hValSlopeBound (one_lt_pow₀ h two_ne_zero)
  have hd : v (x₁ - x₂) ≤ w := by
    have hValTwoX1 : v (2 * x₁) = 1 := by rw [map_mul, h2, hx1, one_mul]
    have hsum : v (x₁ + x₂) = 1 := by
      have e : x₁ + x₂ = 2 * x₁ - (x₁ - x₂) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left v (hValTwoX1 ▸ h12), hValTwoX1]
    have e : (3 * x₁ ^ 2 + A) - (3 * x₂ ^ 2 + A) = 3 * (x₁ - x₂) * (x₁ + x₂) := by ring
    have hle := Valuation.map_sub_le v hB1LeW hB2LeW
    rwa [e, map_mul, map_mul, h3, hsum, one_mul, mul_one] at hle
  have hd' : v (x₂ - x₁) ≤ w := by rwa [Valuation.map_sub_swap]
  have h4 := (val_four_eighteen_twentyseven_eq_one (v := v) h2 h3).1
  rcases hDepthCase with hDiscrEqSq | ⟨hlt, hSlopeSumLt1⟩
  · refine (hiff.2 ?_).ne hDiscrEqSq
    have e : (3 * x₁ ^ 2 + A) ^ 2 - 4 * (3 * x₁) * y₁ ^ 2 =
        (4 * ℓ * y₁) * (x₁ - x₂) * (x₁ - x₃) + (x₁ - x₂) * (x₁ - x₂) * (x₁ - x₃) ^ 2 -
          y₁ * y₁ * (4 * ((x₁ - x₂) + (x₁ - x₃))) := by
      linear_combination (3 * x₁ ^ 2 + A + 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃)) * hl₁ -
        4 * y₁ ^ 2 * hx₃
    rw [e]
    refine Valuation.map_sub_lt v (Valuation.map_add_lt v ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine val_mul_three_lt_sq ?_ hd h13 hw0
      rw [map_mul, map_mul, h4, one_mul]
      exact (mul_le_of_le_one_left' hl).trans hY1LeW
    · rw [map_mul, map_mul, map_pow]
      exact val_mul_three_lt_sq hd hd (pow_lt_one₀ zero_le h13 two_ne_zero) hw0
    · rw [map_mul, map_mul]
      refine val_mul_three_lt_sq hY1LeW hY1LeW ?_ hw0
      rw [map_mul, h4, one_mul]
      exact Valuation.map_add_lt v h12 h13
  · obtain ⟨hb1, hy1, -, -, hy1Ne⟩ := deep_singular_slope_ratio_unit h2 h3 hA hD hs₁ hlt
    obtain ⟨-, hy2, -, -, hy2Ne⟩ := deep_singular_slope_ratio_unit h2 h3 hA hD hs₂ (hw ▸ hlt)
    rw [hw] at hy2
    have hTwoNeZero : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have hMulLtW : ∀ {a b : K}, v a ≤ w → v b < 1 → v (a * b) < w := fun {a b} ha hb => by
      rw [map_mul]
      calc v a * v b ≤ w * v b := mul_le_mul_of_nonneg_right ha zero_le
        _ < w * 1 := mul_lt_mul_of_pos_left hb hw0
        _ = w := mul_one w
    have hq₁ : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) < 1 := by
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ = ((x₁ - x₂) * (x₁ - x₃)) / (2 * y₁) := by
        rw [← hl₁]
        field_simp
      rw [e, map_div₀, show v (2 * y₁) = w by rw [map_mul, h2, one_mul, hy1]]
      exact (div_lt_one₀ hw0).2 (hMulLtW hd h13)
    have hq₂ : v ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) < 1 := by
      have e : (3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ = ((x₂ - x₁) * (x₂ - x₃)) / (2 * y₂) := by
        rw [← hl₂]
        field_simp
      rw [e, map_div₀, show v (2 * y₂) = w by rw [map_mul, h2, one_mul, hy2]]
      exact (div_lt_one₀ hw0).2 (hMulLtW hd' h23)
    have hValSlopeBound : v (2 * ℓ) < 1 := by
      have e : 2 * ℓ = ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) -
          ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) - ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) := by ring
      rw [e]
      exact Valuation.map_sub_lt v (Valuation.map_sub_lt v hSlopeSumLt1 hq₁) hq₂
    rw [map_mul, h2, one_mul] at hValSlopeBound
    have e : 3 * x₁ ^ 2 + A = 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃) := by linear_combination hl₁
    have hlt' : v (3 * x₁ ^ 2 + A) < w := by
      rw [e]
      refine Valuation.map_add_lt v ?_ (hMulLtW hd h13)
      rw [map_mul, map_mul, h2, one_mul, hy1]
      calc v ℓ * w < 1 * w := mul_lt_mul_of_pos_right hValSlopeBound hw0
        _ = w := one_mul w
    exact hlt'.ne hb1

private lemma deep_slope_diff_or_sum_lt_one (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : IsValSingularAffinePair v A B x₁ y₁) (hs₂ : IsValSingularAffinePair v A B x₂ y₂)
    (hDeep1 : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₁ y₁ ^ 2)
    (hDeep2 : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₂ y₂ ^ 2) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 ∨
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  obtain ⟨-, -, hu₁, hq₁, -⟩ := deep_singular_slope_ratio_unit h2 h3 hA hD hs₁ hDeep1
  obtain ⟨-, -, hu₂, hq₂, -⟩ := deep_singular_slope_ratio_unit h2 h3 hA hD hs₂ hDeep2
  set s₁ := (3 * x₁ ^ 2 + A) / (2 * y₁)
  set s₂ := (3 * x₂ ^ 2 + A) / (2 * y₂)
  have hx := val_x_sub_lt_one_of_mult_singular h2 h3 hA hs₁ hs₂
  have hProdLt : v ((s₁ - s₂) * (s₁ + s₂)) < 1 := by
    have e : (s₁ - s₂) * (s₁ + s₂) = (s₁ ^ 2 - 3 * x₁) - (s₂ ^ 2 - 3 * x₂) + 3 * (x₁ - x₂) := by
      ring
    rw [e]
    refine Valuation.map_add_lt v (Valuation.map_sub_lt v hq₁ hq₂) ?_
    rwa [map_mul, h3, one_mul]
  by_cases h : v (s₁ - s₂) < 1
  · exact Or.inl h
  · right
    rw [map_mul] at hProdLt
    exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le (not_lt.1 h)) hProdLt

private def IsDeepSlopeAnchor (v : Valuation K ℤᵐ⁰) (A B r : K) : Prop :=
  ∃ x y : K, IsValSingularAffinePair v A B x y ∧ v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 ∧
    r = (3 * x ^ 2 + A) / (2 * y)

private lemma deep_slope_diff_lt_one_of_same_side (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ r : K}
    (hs₁ : IsValSingularAffinePair v A B x₁ y₁) (hs₂ : IsValSingularAffinePair v A B x₂ y₂)
    (hDeep1 : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₁ y₁ ^ 2)
    (hDeep2 : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₂ y₂ ^ 2)
    (hr : IsDeepSlopeAnchor v A B r)
    (hiff : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  by_cases h : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1
  · simpa using Valuation.map_sub_lt v h (hiff.1 h)
  · obtain ⟨x, y, hs, hlt, rfl⟩ := hr
    have h' := mt hiff.2 h
    have a₁ := (deep_slope_diff_or_sum_lt_one h2 h3 hA hD hs₁ hs hDeep1 hlt).resolve_left h
    have a₂ := (deep_slope_diff_or_sum_lt_one h2 h3 hA hD hs₂ hs hDeep2 hlt).resolve_left h'
    have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) =
        ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x ^ 2 + A) / (2 * y)) -
          ((3 * x₂ ^ 2 + A) / (2 * y₂) + (3 * x ^ 2 + A) / (2 * y)) := by ring
    rw [e]
    exact Valuation.map_sub_lt v a₁ a₂

private lemma withZero_log_singularDepth_props (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDn : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {x y : K}
    (hs : IsValSingularAffinePair v A B x y) :
    WithZero.exp (WithZero.log (singularDepth v A x y)) = singularDepth v A x y ∧
      WithZero.log (singularDepth v A x y) < 0 ∧ -(n : ℤ) ≤ 2 * WithZero.log (singularDepth v A x y) ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 ↔
        -(n : ℤ) < 2 * WithZero.log (singularDepth v A x y)) := by
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDn]; exact WithZero.exp_ne_zero
  obtain ⟨hw0, hw1, hle, -⟩ := singularDepth_pos_and_sq_bounds h2 h3 hA hD hs
  set w := singularDepth v A x y
  have he : WithZero.exp (WithZero.log w) = w := WithZero.exp_log hw0.ne'
  have hsq : w ^ 2 = WithZero.exp (2 * WithZero.log w) := by
    rw [two_mul, WithZero.exp_add, he, sq]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hw1
    exact hw1
  · rwa [hDn, hsq, WithZero.exp_le_exp] at hle
  · rw [hDn, hsq, WithZero.exp_lt_exp]

open Classical in
private def multComponentCodeAux (v : Valuation K ℤᵐ⁰) (A B : K) (r x y : K) : ℕ :=
  2 * (-WithZero.log (singularDepth v A x y)).toNat - if v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 ∧
    v ((3 * x ^ 2 + A) / (2 * y) - r) < 1 then 1 else 0

private lemma multComponentCodeAux_bounds (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDn : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x y : K}
    (hs : IsValSingularAffinePair v A B x y) : 0 < multComponentCodeAux v A B r x y ∧ multComponentCodeAux v A B r x y ≤ n := by
  obtain ⟨-, hL, hle, hlt⟩ := withZero_log_singularDepth_props h2 h3 hA hDn hs
  have hi : ((-WithZero.log (singularDepth v A x y)).toNat : ℤ) = -WithZero.log (singularDepth v A x y) :=
    Int.toNat_of_nonneg (by omega)
  unfold multComponentCodeAux
  split_ifs with h
  · have := hlt.1 h.1
    omega
  · omega

private lemma eq_depth_of_eq_multComponentCodeAux (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDn : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x₁ y₁ x₂ y₂ : K}
    (hs₁ : IsValSingularAffinePair v A B x₁ y₁) (hs₂ : IsValSingularAffinePair v A B x₂ y₂)
    (h : multComponentCodeAux v A B r x₁ y₁ = multComponentCodeAux v A B r x₂ y₂) :
    singularDepth v A x₂ y₂ = singularDepth v A x₁ y₁ ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) = singularDepth v A x₁ y₁ ^ 2 ∨
        (v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₁ y₁ ^ 2 ∧
          v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₂ y₂ ^ 2 ∧
          (v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔
            v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1))) := by
  obtain ⟨e₁, hL₁, -, -⟩ := withZero_log_singularDepth_props h2 h3 hA hDn hs₁
  obtain ⟨e₂, hL₂, -, -⟩ := withZero_log_singularDepth_props h2 h3 hA hDn hs₂
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDn]; exact WithZero.exp_ne_zero
  have hle₁ := (singularDepth_pos_and_sq_bounds h2 h3 hA hD hs₁).2.2.1
  set L₁ := WithZero.log (singularDepth v A x₁ y₁)
  set L₂ := WithZero.log (singularDepth v A x₂ y₂)
  have hi₁ : ((-L₁).toNat : ℤ) = -L₁ := Int.toNat_of_nonneg (by omega)
  have hi₂ : ((-L₂).toNat : ℤ) = -L₂ := Int.toNat_of_nonneg (by omega)
  unfold multComponentCodeAux at h
  have hc : L₁ = L₂ ∧ ((v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₁ y₁ ^ 2 ∧
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1) ↔ (v (4 * A ^ 3 + 27 * B ^ 2) <
        singularDepth v A x₂ y₂ ^ 2 ∧ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1)) := by
    split_ifs at h with c₁ c₂ c₂
    · exact ⟨by omega, iff_of_true c₁ c₂⟩
    · omega
    · omega
    · exact ⟨by omega, iff_of_false c₁ c₂⟩
  have hw : singularDepth v A x₂ y₂ = singularDepth v A x₁ y₁ := by rw [← e₁, ← e₂, hc.1]
  refine ⟨hw, or_iff_not_imp_left.2 fun hE => ?_⟩
  have d₁ := lt_of_le_of_ne hle₁ hE
  have d₂ : v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x₂ y₂ ^ 2 := hw ▸ d₁
  exact ⟨d₁, d₂, fun c => (hc.2.1 ⟨d₁, c⟩).2, fun c => (hc.2.2 ⟨d₂, c⟩).2⟩

private lemma shortWeierstrassOver_eq_of_nonsingular {x y : K} (h : (shortWeierstrassOver A B).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have he := h.1
  rw [Affine.equation_iff] at he
  simpa [shortWeierstrassOver] using he

open Classical in
private def multComponentCode [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K) (r : K) :
    (shortWeierstrassOver A B).toAffine.Point → ℕ
  | .zero => 0
  | .some x y _ => if v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1 then multComponentCodeAux v A B r x y else 0

private lemma multComponentCode_zero_iff_and_le [DecidableEq K] (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    {n : ℕ} (hDn : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) (r : K)
    (P : (shortWeierstrassOver A B).toAffine.Point) :
    (multComponentCode v A B r P = 0 ↔ ¬ HasSingularValReduction v P) ∧ multComponentCode v A B r P ≤ n := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨iff_of_true rfl id, Nat.zero_le n⟩
  · by_cases hP : v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1
    · have hc := multComponentCodeAux_bounds h2 h3 hA hDn (r := r) ⟨shortWeierstrassOver_eq_of_nonsingular h, hP⟩
      simp only [multComponentCode, ite_eq_left hP]
      exact ⟨iff_of_false hc.1.ne' (not_not.2 hP), hc.2⟩
    · simp only [multComponentCode, ite_eq_right hP]
      exact ⟨iff_of_true trivial hP, Nat.zero_le n⟩

private lemma not_singular_sub_of_eq_multComponentCode [DecidableEq K]
    (hsub : ∀ P Q : (shortWeierstrassOver A B).toAffine.Point, ¬ HasSingularValReduction v P →
      ¬ HasSingularValReduction v Q → ¬ HasSingularValReduction v (P - Q))
    (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDn : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r : K}
    (hr : ∀ x y : K, IsValSingularAffinePair v A B x y → v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 →
      IsDeepSlopeAnchor v A B r)
    (P Q : (shortWeierstrassOver A B).toAffine.Point)
    (hPQ : multComponentCode v A B r P = multComponentCode v A B r Q) : ¬ HasSingularValReduction v (P - Q) := by
  have sP := multComponentCode_zero_iff_and_le h2 h3 hA hDn r P
  have sQ := multComponentCode_zero_iff_and_le h2 h3 hA hDn r Q
  by_cases hP : HasSingularValReduction v P
  swap
  · exact hsub P Q hP (sQ.1.1 (hPQ ▸ sP.1.2 hP))
  have hQ : HasSingularValReduction v Q := not_not.1 fun hQ => sP.1.1 (hPQ.trans (sQ.1.2 hQ)) hP
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDn]; exact WithZero.exp_ne_zero
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact hP.elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact hQ.elim
  have hs₁ : IsValSingularAffinePair v A B x₁ y₁ := ⟨shortWeierstrassOver_eq_of_nonsingular h₁, hP⟩
  have hs₂ : IsValSingularAffinePair v A B x₂ y₂ := ⟨shortWeierstrassOver_eq_of_nonsingular h₂, hQ⟩
  have hcode : multComponentCodeAux v A B r x₁ y₁ = multComponentCodeAux v A B r x₂ y₂ := by
    simp only [multComponentCode] at hPQ
    rwa [ite_eq_left hs₁.2, ite_eq_left hs₂.2] at hPQ
  obtain ⟨hw, hDepthCase⟩ := eq_depth_of_eq_multComponentCodeAux h2 h3 hA hDn hs₁ hs₂ hcode
  have hneg : (shortWeierstrassOver A B).toAffine.negY x₂ y₂ = -y₂ := by
    simp [Affine.negY, shortWeierstrassOver]
  rw [sub_eq_add_neg, Affine.Point.neg_some]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassOver A B).toAffine.negY x₂
      ((shortWeierstrassOver A B).toAffine.negY x₂ y₂)
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact id
  have e₃ := shortWeierstrassOver_eq_of_nonsingular
    (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂) hxy)
  rw [Affine.Point.add_some hxy]
  intro h3s
  rw [Affine.negY_negY] at hxy
  have hxy' : ¬(x₁ = x₂ ∧ y₁ = -(shortWeierstrassOver A B).toAffine.negY x₂ y₂) := by
    rwa [hneg, neg_neg]
  set ℓ := (shortWeierstrassOver A B).toAffine.slope x₁ x₂ y₁ ((shortWeierstrassOver A B).toAffine.negY x₂ y₂)
    with hℓ
  have hX : (shortWeierstrassOver A B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [shortWeierstrassOver]
  have hAddSing : v ((shortWeierstrassOver A B).toAffine.addX x₁ x₂ ℓ) ≤ 1 ∧
      v ((shortWeierstrassOver A B).toAffine.addY x₁ x₂ y₁ ℓ) < 1 ∧
      v (3 * (shortWeierstrassOver A B).toAffine.addX x₁ x₂ ℓ ^ 2 + A) < 1 := h3s
  rw [hX] at hAddSing e₃
  have e₂' : (shortWeierstrassOver A B).toAffine.negY x₂ y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := by
    rw [hneg, neg_sq]
    exact hs₂.1
  obtain ⟨hl₁, hl₂⟩ := tangent_chord_quad_identities hs₁.1 e₂' hxy' hℓ
  have hs2Neg : IsValSingularAffinePair v A B x₂ ((shortWeierstrassOver A B).toAffine.negY x₂ y₂) := by
    rw [hneg]
    exact ⟨by rw [neg_sq]; exact hs₂.1, hQ.1, by rw [Valuation.map_neg]; exact hQ.2.1, hQ.2.2⟩
  refine no_equal_depth_sum_singular h2 h3 hA hD hs₁ hs2Neg ⟨e₃, hAddSing⟩ (by ring) hl₁ hl₂ ?_ ?_
  · rw [hneg, ← hw]
    simp only [singularDepth, Valuation.map_neg]
  · rcases hDepthCase with h | ⟨hDeep1, hDeep2, hiff⟩
    · exact Or.inl h
    · refine Or.inr ⟨hDeep1, ?_⟩
      have hSlopeDiffLt := deep_slope_diff_lt_one_of_same_side h2 h3 hA hD hs₁ hs₂ hDeep1 hDeep2 (hr x₁ y₁ hs₁ hDeep1) hiff
      rw [hneg]
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * -y₂) =
          (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) := by
        rw [mul_neg, div_neg, ← sub_eq_add_neg]
      rwa [e]

private theorem subgroupToMultComponent_holds : SubgroupToMultComponentProp := by
  intro hsub K _ _ v A B h2 h3 hA hB n hDn P
  have hSubClosed := hsub K v A B h2 h3 hA.le hB
  obtain ⟨r, hr⟩ : ∃ r : K, ∀ x y : K, IsValSingularAffinePair v A B x y →
      v (4 * A ^ 3 + 27 * B ^ 2) < singularDepth v A x y ^ 2 → IsDeepSlopeAnchor v A B r := by
    by_cases h : ∃ r, IsDeepSlopeAnchor v A B r
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ _ _ _ => hr⟩
    · exact ⟨0, fun x y hs hlt => absurd ⟨_, x, y, hs, hlt, rfl⟩ h⟩
  have h0 : ¬ HasSingularValReduction v (0 : (shortWeierstrassOver A B).toAffine.Point) := id
  have hNsmulClosed : ∀ R : (shortWeierstrassOver A B).toAffine.Point, ¬ HasSingularValReduction v R →
      ∀ c : ℕ, ¬ HasSingularValReduction v (c • R) := by
    intro R hR c
    induction c with
    | zero => rw [zero_smul]; exact h0
    | succ c ih =>
      rw [succ_nsmul, ← sub_neg_eq_add]
      exact hSubClosed _ _ ih (by rw [← zero_sub]; exact hSubClosed _ _ h0 hR)
  have main : ∀ a b : ℕ, a < b → b < n + 2 →
      multComponentCode v A B r (a • P) = multComponentCode v A B r (b • P) →
      ¬ HasSingularValReduction v ((n + 2).factorial • P) := by
    intro a b hab hb he
    have hm := not_singular_sub_of_eq_multComponentCode hSubClosed h2 h3 hA hDn hr (b • P) (a • P) he.symm
    have e : b • P - a • P = (b - a) • P := by
      rw [show b • P = (b - a) • P + a • P by rw [← add_nsmul, Nat.sub_add_cancel hab.le],
        add_sub_cancel_right]
    rw [e] at hm
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (show b - a ≤ n + 2 by omega)
    rw [hc, mul_comm, mul_smul]
    exact hNsmulClosed _ hm c
  obtain ⟨j, hj, k, hk, hNe, hjk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 2)) (t := Finset.range (n + 1)) (by simp)
    (f := fun m : ℕ => multComponentCode v A B r (m • P))
    (fun m _ => Finset.mem_range.2 (Nat.lt_succ_of_le (multComponentCode_zero_iff_and_le h2 h3 hA hDn r _).2))
  simp only [Finset.mem_range] at hj hk
  rcases lt_or_gt_of_ne hNe with h | h
  · exact main j k h hk hjk
  · exact main k j h hj hjk.symm

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure DiscreteUniformizerStep (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma DiscreteUniformizerStep.pow_strictAnti (hγ : DiscreteUniformizerStep v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma DiscreteUniformizerStep.mono (hγ : DiscreteUniformizerStep v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.pow_strictAnti h).le

private lemma val_mul_le_pow_add {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma val_pow_le_pow_mul {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma val_unit_mul_le_pow {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma DiscreteUniformizerStep.add (hγ : DiscreteUniformizerStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma DiscreteUniformizerStep.sub_le_pow_min (hγ : DiscreteUniformizerStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma DiscreteUniformizerStep.le_pow_succ_of_pow_le (hγ : DiscreteUniformizerStep v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.pow_strictAnti hm))

private lemma val_le_of_add_and_sub_le (hv2 : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, hv2, one_mul] at h

private lemma exists_discreteUniformizerStep (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (hvDeg : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ DiscreteUniformizerStep v (WithZero.exp n) := by
  have hNe : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have hLogNeg : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hNe, WithZero.exp_zero]
    exact hvDeg
  obtain ⟨n, ⟨pi0, hPiNeZero, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log hNe).symm, hLogNeg⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases hz0 : z = 0
  · simp [hz0]
  set w := z / pi0 ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero hz0 (pow_ne_zero _ hPiNeZero)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have hValZ : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * pi0 ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ hPiNeZero)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [hValZ, ← WithZero.exp_nsmul] at hz
  rw [hValZ, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section MvPolynomialPolynomialConstBallData

variable {K : Type} [Field K] {A B : K}

private lemma shortWeierstrassOver_negY (x y : K) : (shortWeierstrassOver A B).toAffine.negY x y = -y := by
  simp [shortWeierstrassOver]

private lemma collinear_triple_slope_relations [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (shortWeierstrassOver A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortWeierstrassOver A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (shortWeierstrassOver A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassOver A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(shortWeierstrassOver A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [shortWeierstrassOver]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, shortWeierstrassOver]
  · intro hx hy
    subst hx hy
    have hNe : y₁ ≠ (shortWeierstrassOver A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl hNe]
    have h2 : y₁ - (shortWeierstrassOver A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hNe
    rw [shortWeierstrassOver_negY] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [shortWeierstrassOver]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma additive_singular_coords_le_gamma [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : DiscreteUniformizerStep v γ) (hv3 : v 3 = 1) (hA : v A < 1) {P : (shortWeierstrassOver A B).toAffine.Point}
    (hP : HasSingularValReduction v P) :
    ∃ x y : K, ∃ h : (shortWeierstrassOver A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have hVal3XSq : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, hv3, one_mul, map_pow] at hVal3XSq
    by_contra hx
    exact absurd hVal3XSq (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [shortWeierstrassOver] at he
  linear_combination he

private lemma no_four_consecutive_additive_singular_multiples [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : DiscreteUniformizerStep v γ) (hv2 : v 2 = 1) (hv3 : v 3 = 1) (hA : v A < 1)
    (hred : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (shortWeierstrassOver A B).toAffine.Point)
    (h₁ : HasSingularValReduction v P) (h₂ : HasSingularValReduction v (2 • P))
    (h₃ : HasSingularValReduction v (3 • P)) (h₄ : HasSingularValReduction v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := additive_singular_coords_le_gamma hγ hv3 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := additive_singular_coords_le_gamma hγ hv3 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := additive_singular_coords_le_gamma hγ hv3 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, hx4, -, -⟩ := additive_singular_coords_le_gamma hγ hv3 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨sl1, s₁, -, l₁, t₁⟩ := collinear_triple_slope_relations k₁
  obtain ⟨sl2, s₂, l₂, -, -⟩ := collinear_triple_slope_relations k₂
  obtain ⟨sl3, s₃, -, -, t₃⟩ := collinear_triple_slope_relations k₃
  rw [shortWeierstrassOver_negY] at l₁
  have t₁' := t₁ rfl rfl
  have t3' := t₃ rfl rfl
  have hℓ₁ : v sl1 ≤ γ ^ 1 := hγ.le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v sl2 ≤ γ ^ 1 := hγ.le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have hsl3 : v sl3 ≤ γ ^ 1 := hγ.le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) hx4) (by norm_num)) (by norm_num)
  have eA : A = 2 * sl1 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have hSumY12 : y₂ + y₁ = -(sl1 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.sub_le_pow_min (val_mul_le_pow_add (val_unit_mul_le_pow hv2.le hℓ₁) hy₁)
      (val_unit_mul_le_pow hv3.le (val_pow_le_pow_mul hx₁ 2))) (by norm_num)
  have hB2 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy₁ 2) (val_pow_le_pow_mul hx₁ 3)) (val_mul_le_pow_add hA2 hx₁))
      (by norm_num)
  have hValBLe3 : v B ≤ γ ^ 3 := by
    by_contra hValBLe3
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [hSumY12, Valuation.map_neg]
      exact hγ.mono (val_mul_le_pow_add hℓ₁ (hγ.sub_le_pow_min hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (val_mul_le_pow_add hℓ₂ (hγ.sub_le_pow_min hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := val_le_of_add_and_sub_le hv2 hp hm
    exact hValBLe3 (by
      rw [eB]
      exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy 2) (val_pow_le_pow_mul hx₁ 3)) (val_mul_le_pow_add hA2 hx₁))
        (by norm_num))
  have hy1Le2 : v y₁ ≤ γ ^ 2 := by
    refine hγ.le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (val_pow_le_pow_mul hx₁ 3) (val_mul_le_pow_add hA2 hx₁)) hValBLe3) (by norm_num)
  have hy2Le2 : v y₂ ≤ γ ^ 2 := by
    refine hγ.le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (val_pow_le_pow_mul hx₂ 3) (val_mul_le_pow_add hA2 hx₂)) hValBLe3) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨hA3, hBLe4⟩ := hT
    have hx1Le2 : v x₁ ≤ γ ^ 2 := by
      refine hγ.le_pow_succ_of_pow_le (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy1Le2 2) (val_mul_le_pow_add hA3 hx₁)) hBLe4) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.le_pow_succ_of_pow_le (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy2Le2 2) (val_mul_le_pow_add hA3 hx₂)) hBLe4) (by norm_num)
    by_cases hBLe5 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.le_pow_succ_of_pow_le (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (val_pow_le_pow_mul hx1Le2 3) (val_mul_le_pow_add hA3 hx1Le2)) hBLe5) (by norm_num)
      have hValALe4 : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.sub_le_pow_min (val_mul_le_pow_add (val_unit_mul_le_pow hv2.le hℓ₁) hy)
          (val_unit_mul_le_pow hv3.le (val_pow_le_pow_mul hx1Le2 2))) (by norm_num)
      refine hred ⟨hValALe4, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy 2) (val_pow_le_pow_mul hx1Le2 3)) (val_mul_le_pow_add hValALe4 hx1Le2))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [hSumY12, Valuation.map_neg]
        exact hγ.mono (val_mul_le_pow_add hℓ₁ (hγ.sub_le_pow_min hx₂' hx1Le2)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (val_mul_le_pow_add hℓ₂ (hγ.sub_le_pow_min hx₂' hx1Le2)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := val_le_of_add_and_sub_le hv2 hp hm
      exact hBLe5 (by
        rw [eB]
        exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy 2) (val_pow_le_pow_mul hx1Le2 3)) (val_mul_le_pow_add hA3 hx1Le2))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (val_mul_le_pow_add (val_unit_mul_le_pow hv2.le hℓ₁) hy1Le2) (by norm_num)
    have u2 : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t3']
      exact hγ.mono (val_mul_le_pow_add (val_unit_mul_le_pow hv2.le hsl3) hy2Le2) (by norm_num)
    have hx2Eq : x₂ = sl1 ^ 2 - 2 * x₁ := by linear_combination s₁
    have hNineX1Sq : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * sl1 ^ 4
        + 2 * (2 * (3 * (sl1 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + sl1 ^ 2 - 2 * x₁)) * hx2Eq
    have hValX1SqLe3 : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.sub_le_pow_min (hγ.sub_le_pow_min u2 u₁) (val_unit_mul_le_pow hv3.le (val_pow_le_pow_mul hℓ₁ 4)))
        (val_unit_mul_le_pow hv2.le (val_unit_mul_le_pow hv2.le (val_unit_mul_le_pow hv3.le
          (val_mul_le_pow_add (val_pow_le_pow_mul hℓ₁ 2) hx₁))))
      rw [← hNineX1Sq, map_mul, hv3, one_mul, map_mul, hv3, one_mul] at this
      exact hγ.mono this (by norm_num)
    have hx1Le2 : v x₁ ≤ γ ^ 2 := hγ.le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) hValX1SqLe3 (by norm_num)
    have hA3 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.sub_le_pow_min u₁ (val_unit_mul_le_pow hv3.le (val_pow_le_pow_mul hx1Le2 2))) (by norm_num)
    refine ⟨hA3, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.sub_le_pow_min (hγ.sub_le_pow_min (val_pow_le_pow_mul hy1Le2 2) (val_pow_le_pow_mul hx1Le2 3)) (val_mul_le_pow_add hA3 hx1Le2))
      (by norm_num)

end MvPolynomialPolynomialConstBallData

private theorem subgroupToAdditiveComponent_holds : SubgroupToAdditiveComponentProp := by
  intro hsub K _ _ v A B hv2 hv3 hA hB hred P
  have hZeroNotSing : ¬ HasSingularValReduction v (0 : (shortWeierstrassOver A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (shortWeierstrassOver A B).toAffine.Point,
      ¬ HasSingularValReduction v Q → ¬ HasSingularValReduction v (-Q) := fun Q hQ => by
    simpa using hsub K v A B hv2 hv3 hA.le hB.le 0 Q hZeroNotSing hQ
  have hAddClosed : ∀ Q R : (shortWeierstrassOver A B).toAffine.Point, ¬ HasSingularValReduction v Q →
      ¬ HasSingularValReduction v R → ¬ HasSingularValReduction v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B hv2 hv3 hA.le hB.le Q (-R) hQ (hneg R hR)
  have hNsmulClosed : ∀ (n : ℕ) (Q : (shortWeierstrassOver A B).toAffine.Point),
      ¬ HasSingularValReduction v Q → ¬ HasSingularValReduction v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using hZeroNotSing
    | succ n ih => rw [succ_nsmul]; exact hAddClosed _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → HasSingularValReduction v (k • P) := fun k m hkm12 => by
    by_contra h
    have := hNsmulClosed m _ h
    rw [smul_smul, (mul_comm m k).trans hkm12] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hred ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, hvz0Lt1⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := exists_discreteUniformizerStep v hz₀ hvz0Lt1
  have hNotMinimalGamma : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, h6Bound⟩
    refine hred ⟨h4.trans ?_, h6Bound.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact no_four_consecutive_additive_singular_multiples hγ hv2 hv3 hA hNotMinimalGamma P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

variable {p : ℕ} [Fact p.Prime]

private lemma rat_padicValuation_eq_exp {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = WithZero.exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma rat_padicValuation_le_one_iff (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ IsPadicIntegralRat p x := by
  unfold IsPadicIntegralRat
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [rat_padicValuation_eq_exp hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

private lemma rat_padicValuation_lt_one_iff (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ IsPadicPosValRat p x := by
  unfold IsPadicPosValRat
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [rat_padicValuation_eq_exp hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma int_padicValuation_eq_exp {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = WithZero.exp (-(padicValInt p m : ℤ)) := by
  rw [rat_padicValuation_eq_exp (by exact_mod_cast hm), padicValRat.of_int]

private lemma int_padicValuation_le_exp_iff_pow_dvd (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ WithZero.exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [int_padicValuation_eq_exp hm, WithZero.exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma int_padicValuation_le_one (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma int_padicValuation_lt_one_iff_dvd (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma int_padicValuation_eq_one_of_not_dvd {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma rat_padicValuation_two_eq_one (hpGe5 : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine int_padicValuation_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma rat_padicValuation_three_eq_one (hpGe5 : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine int_padicValuation_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma hasSingularModPReduction_iff_val {A B : ℤ} (P : ShortPt A B) :
    HasSingularModPReduction p P ↔
      HasSingularValReduction (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show IsPadicIntegralRat p x ∧ IsPadicPosValRat p y ∧ IsPadicPosValRat p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [rat_padicValuation_le_one_iff, rat_padicValuation_lt_one_iff,
      rat_padicValuation_lt_one_iff]

private lemma dvd_B_of_dvd_discr_and_dvd_A {A B : ℤ} (hpGe5 : 5 ≤ p) (hpD : (p : ℤ) ∣ negCubicDiscr A B)
    (hpDvdA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub hpD (dvd_mul_of_dvd_right (dvd_pow hpDvdA three_ne_zero) 4)
  rw [show negCubicDiscr A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold negCubicDiscr; ring] at h
  rcases hpPrimeInt.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (hpPrimeInt.dvd_of_dvd_pow h)
    omega
  · exact hpPrimeInt.dvd_of_dvd_pow h

private theorem valToModPComponent_holds : ValToModPComponentProp := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp hpGe5 P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [hasSingularModPReduction_iff_val] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (rat_padicValuation_two_eq_one hpGe5)
      (rat_padicValuation_three_eq_one hpGe5) (int_padicValuation_le_one A)
      (int_padicValuation_le_one B) P Q hP hQ
  · intro A B hD p hp hpGe5 _ hpDvdA P
    have : Fact p.Prime := ⟨hp⟩
    rw [hasSingularModPReduction_iff_val]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (rat_padicValuation_two_eq_one hpGe5)
      (rat_padicValuation_three_eq_one hpGe5) (int_padicValuation_eq_one_of_not_dvd hpDvdA)
      (int_padicValuation_le_one B) (padicValInt p (negCubicDiscr A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((negCubicDiscr A B : ℤ) : ℚ) := by
      simp [negCubicDiscr]
    rw [hcast, int_padicValuation_eq_exp hD]
  · intro A B _ p hp hpGe5 hpD hpDvdA hred P
    have : Fact p.Prime := ⟨hp⟩
    rw [hasSingularModPReduction_iff_val]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (rat_padicValuation_two_eq_one hpGe5)
      (rat_padicValuation_three_eq_one hpGe5) ((int_padicValuation_lt_one_iff_dvd A).2 hpDvdA)
      ((int_padicValuation_lt_one_iff_dvd B).2 (dvd_B_of_dvd_discr_and_dvd_A hpGe5 hpD hpDvdA)) ?_ P
    rintro ⟨hValALe4, hValBLe6⟩
    exact hred ⟨(int_padicValuation_le_exp_iff_pow_dvd A 4).1 hValALe4,
      (int_padicValuation_le_exp_iff_pow_dvd B 6).1 hValBLe6⟩

/-! ## Section 2: Scaling-Minimal Hall's Conjecture Inequality via `TruthMines.Core.NumberTheory.ABC` -/

private lemma abc_coprime_triple_bound {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w →
      Nat.Coprime u v → (u + v = w ∨ u + w = v ∨ v + w = u) →
      (max u v : ℝ) ≤ K * (ABC.radical (u * v * w) : ℝ) ^ (1 + η) := by
  obtain ⟨K₀, hK₀⟩ := ABC.abc.variants.lt_constant_mul η hη
  refine ⟨max K₀ 1, le_max_right _ _, fun u v w hu hv hw huv hsum => ?_⟩
  have hRpos : 0 < (ABC.radical (u * v * w) : ℝ) :=
    Nat.cast_pos.mpr (ABC.Rational.Probes.radical_pos _)
  have hKle : K₀ ≤ max K₀ 1 := le_max_left _ _
  have hpair : ∀ a b c : ℕ, a + b = c → Nat.Coprime a b →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro a b c hab hcop x hx y hy hxy
    have hbc : Nat.Coprime b c := by rw [← hab, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    have hac : Nat.Coprime a c := by rw [← hab]; exact Nat.coprime_self_add_right.mpr hcop
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  rcases hsum with h1 | h2 | h3
  · have hb := (hK₀ u v w hu hv hw (hpair u v w h1 huv) h1).le
    have hmax : (max u v : ℝ) ≤ (w : ℝ) := by exact_mod_cast (max_le (by omega) (by omega))
    exact hmax.trans (hb.trans (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hRpos.le _)))
  · have huw : Nat.Coprime u w := by
      have : Nat.Coprime u (u + w) := h2.symm ▸ huv
      exact Nat.coprime_self_add_right.mp this
    have hb := (hK₀ u w v hu hw hv (hpair u w v h2 huw) h2).le
    have hrad : u * w * v = u * v * w := by ring
    rw [hrad] at hb
    have hmax : (max u v : ℝ) ≤ (v : ℝ) := by exact_mod_cast (max_le (by omega) le_rfl)
    exact hmax.trans (hb.trans (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hRpos.le _)))
  · have hvw : Nat.Coprime v w := by
      have : Nat.Coprime v (v + w) := h3.symm ▸ huv.symm
      exact Nat.coprime_self_add_right.mp this
    have hb := (hK₀ v w u hv hw hu (hpair v w u h3 hvw) h3).le
    have hrad : v * w * u = u * v * w := by ring
    rw [hrad] at hb
    have hmax : (max u v : ℝ) ≤ (u : ℝ) := by exact_mod_cast (max_le le_rfl (by omega))
    exact hmax.trans (hb.trans (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hRpos.le _)))

private lemma gcd_mul_abc_radical_dvd {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hk : x ^ 3 - y ^ 2 ≠ 0) (hmin : IsScalingMinimalForall x y) :
    let g := Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2)
    let u := x.natAbs ^ 3 / g
    let v := y.natAbs ^ 2 / g
    let w := (x ^ 3 - y ^ 2).natAbs / g
    g * ABC.radical (u * v * w) ∣
      x.natAbs * y.natAbs * weightedDiscrRadical x (x ^ 3 - y ^ 2) := by
  intro g u v w
  have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hy0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hk0 : (x ^ 3 - y ^ 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hx0) 3)
  have hgdvd_k : g ∣ (x ^ 3 - y ^ 2).natAbs := by
    have h1 : (g : ℤ) ∣ x ^ 3 := by
      have : g ∣ (x ^ 3).natAbs := by rw [Int.natAbs_pow]; exact Nat.gcd_dvd_left _ _
      exact Int.ofNat_dvd_left.mpr this
    have h2 : (g : ℤ) ∣ y ^ 2 := by
      have : g ∣ (y ^ 2).natAbs := by rw [Int.natAbs_pow]; exact Nat.gcd_dvd_right _ _
      exact Int.ofNat_dvd_left.mpr this
    exact Int.ofNat_dvd_left.mp (dvd_sub h1 h2)
  have hu0 : u ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hg_pos.ne', Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hx0) 3) (Nat.gcd_dvd_left _ _)⟩
  have hv0 : v ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hg_pos.ne', Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hy0) 2) (Nat.gcd_dvd_right _ _)⟩
  have hw0 : w ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hg_pos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hgdvd_k⟩
  have huvw0 : u * v * w ≠ 0 := mul_ne_zero (mul_ne_zero hu0 hv0) hw0
  have hrad0 : ABC.radical (u * v * w) ≠ 0 := (ABC.Rational.Probes.radical_pos _).ne'
  have hQ0 : weightedDiscrRadical x (x ^ 3 - y ^ 2) ≠ 0 := by
    unfold weightedDiscrRadical
    refine (Finset.prod_pos fun p hp => ?_).ne'
    have := Nat.pos_of_mem_primeFactors hp
    split_ifs <;> positivity
  have hLHS0 : g * ABC.radical (u * v * w) ≠ 0 := mul_ne_zero hg_pos.ne' hrad0
  have hRHS0 : x.natAbs * y.natAbs * weightedDiscrRadical x (x ^ 3 - y ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx0 hy0) hQ0
  rw [← Nat.factorization_le_iff_dvd hLHS0 hRHS0]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hg_pos.ne' hrad0,
    Nat.factorization_mul (mul_ne_zero hx0 hy0) hQ0,
    Nat.factorization_mul hx0 hy0]
  simp only [Finsupp.add_apply]
  have hfg : g.factorization p = min (3 * x.natAbs.factorization p) (2 * y.natAbs.factorization p) := by
    rw [Nat.factorization_gcd (pow_ne_zero 3 hx0) (pow_ne_zero 2 hy0), Finsupp.inf_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hfrad : (ABC.radical (u * v * w)).factorization p = if p ∣ u * v * w then 1 else 0 := by
    unfold ABC.radical
    by_cases hpd : p ∣ u * v * w
    · have hmem : p ∈ (u * v * w).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, huvw0⟩
      rw [ite_eq_left hpd, ← Finset.mul_prod_erase _ _ hmem]
      dsimp only [id]
      have hnot : ¬ p ∣ ∏ q ∈ (u * v * w).primeFactors.erase p, q := by
        intro hd
        obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hd
        have hq' := Finset.mem_erase.mp hq
        exact hq'.1 ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq'.2)).mp hqp |>.resolve_left hp.ne_one).symm
      rw [Nat.factorization_mul hp.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
        (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne'),
        Finsupp.add_apply, hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnot]
    · rw [ite_eq_right hpd]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hd
      have hpeq : p = q := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hqp |>.resolve_left hp.ne_one
      exact hpd (hpeq ▸ Nat.dvd_of_mem_primeFactors hq)
  have hfQ : (weightedDiscrRadical x (x ^ 3 - y ^ 2)).factorization p =
      if p ∣ (x ^ 3 - y ^ 2).natAbs then (if (p : ℤ) ∣ x then 2 else 1) else 0 := by
    unfold weightedDiscrRadical
    by_cases hpk : p ∣ (x ^ 3 - y ^ 2).natAbs
    · have hmem : p ∈ (x ^ 3 - y ^ 2).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpk, hk0⟩
      rw [ite_eq_left hpk, ← Finset.mul_prod_erase _ _ hmem]
      have hnot : ¬ p ∣ ∏ q ∈ (x ^ 3 - y ^ 2).natAbs.primeFactors.erase p,
          (if (q : ℤ) ∣ x then q ^ 2 else q) := by
        intro hd
        obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hd
        have hq' := Finset.mem_erase.mp hq
        have hqp' : p ∣ q := by
          split_ifs at hqp with hqx
          · exact hp.dvd_of_dvd_pow hqp
          · exact hqp
        exact hq'.1 ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq'.2)).mp hqp' |>.resolve_left hp.ne_one).symm
      have hterm0 : (if (p : ℤ) ∣ x then p ^ 2 else p) ≠ 0 := by
        have := hp.pos; split_ifs <;> positivity
      have hrest0 : (∏ q ∈ (x ^ 3 - y ^ 2).natAbs.primeFactors.erase p,
          (if (q : ℤ) ∣ x then q ^ 2 else q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => by
          have := Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
          split_ifs <;> positivity
      rw [Nat.factorization_mul hterm0 hrest0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      split_ifs <;> simp [Nat.factorization_pow, hp.factorization_self]
    · rw [ite_eq_right hpk]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hd
      have hqp' : p ∣ q := by
        split_ifs at hqp
        · exact hp.dvd_of_dvd_pow hqp
        · exact hqp
      have hpeq : p = q := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hqp' |>.resolve_left hp.ne_one
      exact hpk (hpeq ▸ Nat.dvd_of_mem_primeFactors hq)
  rw [hfg, hfrad, hfQ]
  set a := x.natAbs.factorization p
  set b := y.natAbs.factorization p
  have ha_zero : a = 0 ↔ ¬ (p : ℤ) ∣ x := by
    have h1 := Nat.Prime.pow_dvd_iff_le_factorization hp hx0 (k := 1)
    rw [pow_one, ← Int.ofNat_dvd_left] at h1
    exact ⟨fun h hd => by have := h1.mp hd; omega, fun h => by by_contra hne; exact h (h1.mpr (by omega))⟩
  have hb_zero : b = 0 ↔ ¬ (p : ℤ) ∣ y := by
    have h1 := Nat.Prime.pow_dvd_iff_le_factorization hp hy0 (k := 1)
    rw [pow_one, ← Int.ofNat_dvd_left] at h1
    exact ⟨fun h hd => by have := h1.mp hd; omega, fun h => by by_contra hne; exact h (h1.mpr (by omega))⟩
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · simp only [ha0, hb0, mul_zero, min_self, zero_add]
      by_cases hpd : p ∣ u * v * w
      · have hnotx : ¬ p ∣ x.natAbs := by
          intro h; apply ha_zero.mp ha0; exact Int.ofNat_dvd_left.mpr h
        have hnoty : ¬ p ∣ y.natAbs := by
          intro h; apply hb_zero.mp hb0; exact Int.ofNat_dvd_left.mpr h
        have hnotu : ¬ p ∣ u := fun h => hnotx (hp.dvd_of_dvd_pow (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))
        have hnotv : ¬ p ∣ v := fun h => hnoty (hp.dvd_of_dvd_pow (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))))
        have hpw : p ∣ w := by
          rcases hp.dvd_mul.mp hpd with huv | hpw
          · rcases hp.dvd_mul.mp huv with hpu | hpv
            · exact (hnotu hpu).elim
            · exact (hnotv hpv).elim
          · exact hpw
        have hpk : p ∣ (x ^ 3 - y ^ 2).natAbs := hpw.trans (Nat.div_dvd_of_dvd hgdvd_k)
        rw [ite_eq_left hpd, ite_eq_left hpk, ite_eq_right (ha_zero.mp ha0)]
      · rw [ite_eq_right hpd]; exact Nat.zero_le _
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      simp only [ha0, mul_zero, zero_min, zero_add]
      split_ifs <;> omega
  · by_cases hb0 : b = 0
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      simp only [hb0, mul_zero, min_zero, zero_add, add_zero]
      split_ifs <;> omega
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hpx : (p : ℤ) ∣ x := Decidable.not_not.mp (ha_zero.not.mp ha0)
      have hpy : (p : ℤ) ∣ y := Decidable.not_not.mp (hb_zero.not.mp hb0)
      have hpk : p ∣ (x ^ 3 - y ^ 2).natAbs :=
        Int.ofNat_dvd_left.mp (dvd_sub (dvd_pow hpx (by decide)) (dvd_pow hpy (by decide)))
      have hscale : a ≤ 3 ∨ b ≤ 5 := by
        by_contra! hbad
        refine hmin p hp ⟨?_, ?_⟩
        · exact Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow p hbad.1).trans (Nat.ordProj_dvd x.natAbs p))
        · exact Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow p hbad.2).trans (Nat.ordProj_dvd y.natAbs p))
      rw [ite_eq_left hpk, ite_eq_left hpx]
      split_ifs <;> omega

private theorem scalingMinimalHall_holds : ScalingMinimalHallProp := by
  intro ε hε
  set η : ℝ := ε / (36 + 5 * ε)
  have hden_pos : 0 < 36 + 5 * ε := by linarith
  have hη : 0 < η := div_pos hε hden_pos
  obtain ⟨K, hK1, hABC⟩ := abc_coprime_triple_bound hη
  refine ⟨K ^ ((36 + 5 * ε) / 6), fun x y hne hmin => ?_⟩
  set k := x ^ 3 - y ^ 2
  have hk : k ≠ 0 := sub_ne_zero.mpr hne
  have hQ_nat_pos : 0 < weightedDiscrRadical x k := by
    unfold weightedDiscrRadical
    refine Finset.prod_pos fun p hp => ?_
    have := Nat.pos_of_mem_primeFactors hp
    split_ifs <;> positivity
  set Q : ℝ := (weightedDiscrRadical x k : ℝ)
  have hQ_pos : 1 ≤ Q := Nat.one_le_cast.mpr hQ_nat_pos
  have hK_rpow_ge1 : 1 ≤ K ^ ((36 + 5 * ε) / 6) :=
    Real.one_le_rpow hK1 (by positivity)
  have hRHS_ge1 : 1 ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) :=
    one_le_mul_of_one_le_of_one_le hK_rpow_ge1 (Real.one_le_rpow hQ_pos (by positivity))
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := by intro hy0; exact hk (by simp [k, hy0])
    have hyn : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
    have hk_eq : k.natAbs = y.natAbs ^ 2 := by
      show (0 ^ 3 - y ^ 2).natAbs = y.natAbs ^ 2
      simp [Int.natAbs_pow]
    have hydvd : y.natAbs ^ 2 ∣ weightedDiscrRadical 0 k ^ 5 := by
      have hQ0 : weightedDiscrRadical 0 k ≠ 0 := hQ_nat_pos.ne'
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hyn) (pow_ne_zero 5 hQ0)]
      intro p
      by_cases hp : p.Prime
      swap
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      by_cases hpy : p ∣ y.natAbs
      · have hpk : p ∣ k.natAbs := hk_eq ▸ dvd_pow hpy (by decide)
        have hmem : p ∈ k.natAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, Int.natAbs_ne_zero.mpr hk⟩
        have hle5 : y.natAbs.factorization p ≤ 5 := by
          by_contra! h6
          exact hmin p hp ⟨dvd_zero _, Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow p h6).trans (Nat.ordProj_dvd _ _))⟩
        have hp2 : p ^ 2 ∣ weightedDiscrRadical 0 k := by
          unfold weightedDiscrRadical
          rw [← Finset.mul_prod_erase _ _ hmem]
          simp
        have h2le : 2 ≤ (weightedDiscrRadical 0 k).factorization p := by
          have := (Nat.Prime.pow_dvd_iff_le_factorization hp hQ0).mp hp2
          omega
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpy]; simp
    have hy_le : (y : ℝ) ^ 2 ≤ Q ^ 5 := by
      have : ((y.natAbs ^ 2 : ℕ) : ℝ) ≤ ((weightedDiscrRadical 0 k ^ 5 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (pow_pos hQ_nat_pos 5) hydvd
      simpa [Q] using this
    have hQ5_le : Q ^ 5 ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) := by
      calc Q ^ 5 = 1 * Q ^ (5 : ℝ) := by rw [one_mul, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) :=
            mul_le_mul hK_rpow_ge1 (Real.rpow_le_rpow_of_exponent_le hQ_pos (by linarith))
              (Real.rpow_nonneg (by linarith) _) (by positivity)
    refine max_le (max_le (by simp; linarith) (hy_le.trans hQ5_le)) hRHS_ge1
  · by_cases hy0 : y = 0
    · subst hy0
      have hxn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
      have hk_eq : k.natAbs = x.natAbs ^ 3 := by
        show (x ^ 3 - 0 ^ 2).natAbs = x.natAbs ^ 3
        simp [Int.natAbs_pow]
      have hxdvd : x.natAbs ^ 3 ∣ weightedDiscrRadical x k ^ 5 := by
        have hQ0 : weightedDiscrRadical x k ≠ 0 := hQ_nat_pos.ne'
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 3 hxn) (pow_ne_zero 5 hQ0)]
        intro p
        by_cases hp : p.Prime
        swap
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul]
        by_cases hpx : p ∣ x.natAbs
        · have hpk : p ∣ k.natAbs := hk_eq ▸ dvd_pow hpx (by decide)
          have hmem : p ∈ k.natAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, Int.natAbs_ne_zero.mpr hk⟩
          have hle3 : x.natAbs.factorization p ≤ 3 := by
            by_contra! h4
            exact hmin p hp ⟨Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow p h4).trans (Nat.ordProj_dvd _ _)), dvd_zero _⟩
          have hp2 : p ^ 2 ∣ weightedDiscrRadical x k := by
            unfold weightedDiscrRadical
            rw [← Finset.mul_prod_erase _ _ hmem, ite_eq_left (Int.ofNat_dvd_left.mpr hpx)]
            exact dvd_mul_right _ _
          have h2le : 2 ≤ (weightedDiscrRadical x k).factorization p :=
            (Nat.Prime.pow_dvd_iff_le_factorization hp hQ0).mp hp2
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpx]; simp
      have hx_le : |(x : ℝ)| ^ 3 ≤ Q ^ 5 := by
        have : ((x.natAbs ^ 3 : ℕ) : ℝ) ≤ ((weightedDiscrRadical x k ^ 5 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (pow_pos hQ_nat_pos 5) hxdvd
        have hcast : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by simp
        push_cast at this
        rwa [hcast] at this
      have hQ5_le : Q ^ 5 ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) := by
        calc Q ^ 5 = 1 * Q ^ (5 : ℝ) := by rw [one_mul, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) :=
              mul_le_mul hK_rpow_ge1 (Real.rpow_le_rpow_of_exponent_le hQ_pos (by linarith))
                (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine max_le (max_le (hx_le.trans hQ5_le) (by simp; linarith)) hRHS_ge1
    · -- General case: x ≠ 0, y ≠ 0, x^3 - y^2 ≠ 0
      set g := Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2)
      have hxn : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      have hyn : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
      have hkn : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos hxn 3)
      set u := x.natAbs ^ 3 / g
      set v := y.natAbs ^ 2 / g
      set w := k.natAbs / g
      have hgu : u * g = x.natAbs ^ 3 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hgv : v * g = y.natAbs ^ 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hgdvd_k : g ∣ k.natAbs := by
        have h1 : (g : ℤ) ∣ x ^ 3 := Int.ofNat_dvd_left.mpr (by rw [Int.natAbs_pow]; exact Nat.gcd_dvd_left _ _)
        have h2 : (g : ℤ) ∣ y ^ 2 := Int.ofNat_dvd_left.mpr (by rw [Int.natAbs_pow]; exact Nat.gcd_dvd_right _ _)
        exact Int.ofNat_dvd_left.mp (dvd_sub h1 h2)
      have hgw : w * g = k.natAbs := Nat.div_mul_cancel hgdvd_k
      have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hgu; exact (pow_pos hxn 3).ne' hgu.symm
      have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hgv; exact (pow_pos hyn 2).ne' hgv.symm
      have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hgw; exact hkn.ne' hgw.symm
      have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
      have hsum : u + v = w ∨ u + w = v ∨ v + w = u := by
        have hsign : x.natAbs ^ 3 + y.natAbs ^ 2 = k.natAbs ∨
            x.natAbs ^ 3 + k.natAbs = y.natAbs ^ 2 ∨
            y.natAbs ^ 2 + k.natAbs = x.natAbs ^ 3 := by
          have hx3_cast : ((x.natAbs ^ 3 : ℕ) : ℤ) = |x ^ 3| := by
            rw [← Int.natAbs_pow, Int.natCast_natAbs]
          have hy2_cast : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by
            rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
          have hk_cast : ((k.natAbs : ℕ) : ℤ) = |k| := Int.natCast_natAbs k
          rcases lt_trichotomy (x ^ 3) 0 with hx3n | hx3z | hx3p
          · left
            have hk_neg : k < 0 := by have := sq_nonneg y; dsimp only [k]; linarith
            have hZ : ((x.natAbs ^ 3 + y.natAbs ^ 2 : ℕ) : ℤ) = (k.natAbs : ℤ) := by
              rw [Nat.cast_add, hx3_cast, hy2_cast, hk_cast, abs_of_neg hx3n, abs_of_neg hk_neg]
              dsimp only [k]; ring
            exact_mod_cast hZ
          · exfalso; exact hx0 ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hx3z)
          · rcases lt_or_gt_of_ne hk with hkl | hkg
            · right; left
              have hZ : ((x.natAbs ^ 3 + k.natAbs : ℕ) : ℤ) = ((y.natAbs ^ 2 : ℕ) : ℤ) := by
                rw [Nat.cast_add, hx3_cast, hy2_cast, hk_cast, abs_of_pos hx3p, abs_of_neg hkl]
                dsimp only [k]; ring
              exact_mod_cast hZ
            · right; right
              have hZ : ((y.natAbs ^ 2 + k.natAbs : ℕ) : ℤ) = ((x.natAbs ^ 3 : ℕ) : ℤ) := by
                rw [Nat.cast_add, hx3_cast, hy2_cast, hk_cast, abs_of_pos hx3p, abs_of_pos hkg]
                dsimp only [k]; ring
              exact_mod_cast hZ
        rcases hsign with hs1 | hs2 | hs3
        · left; apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [Nat.add_mul, hgu, hgv, hgw, hs1]
        · right; left; apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [Nat.add_mul, hgu, hgw, hgv, hs2]
        · right; right; apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [Nat.add_mul, hgv, hgw, hgu, hs3]
      have habc := hABC u v w hu_pos hv_pos hw_pos huv_cop hsum
      set M : ℝ := max (|(x : ℝ)| ^ 3) ((y : ℝ) ^ 2)
      have hM_eq : M = ((max (x.natAbs ^ 3) (y.natAbs ^ 2) : ℕ) : ℝ) := by
        have hx_c : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by simp
        have hy_c : ((y.natAbs : ℕ) : ℝ) = |(y : ℝ)| := by simp
        rw [Nat.cast_max, Nat.cast_pow, Nat.cast_pow, hx_c, hy_c, sq_abs]
      have hM_pos : 1 ≤ M := by
        rw [hM_eq]
        exact_mod_cast le_max_of_le_left (Nat.one_le_pow 3 _ hxn)
      have hMg : M = (g : ℝ) * (max u v : ℝ) := by
        rw [hM_eq]
        have : max (x.natAbs ^ 3) (y.natAbs ^ 2) = g * max u v := by
          rw [← hgu, ← hgv, mul_comm u g, mul_comm v g, Nat.mul_max_mul_left]
        exact_mod_cast this
      have hdvd := gcd_mul_abc_radical_dvd hx0 hy0 hk hmin
      have hprod_le : (g : ℝ) * (ABC.radical (u * v * w) : ℝ) ≤ |(x : ℝ)| * |(y : ℝ)| * Q := by
        have hnat : g * ABC.radical (u * v * w) ≤ x.natAbs * y.natAbs * weightedDiscrRadical x k :=
          Nat.le_of_dvd (mul_pos (mul_pos hxn hyn) hQ_nat_pos) hdvd
        have hcast : ((g * ABC.radical (u * v * w) : ℕ) : ℝ) ≤
            ((x.natAbs * y.natAbs * weightedDiscrRadical x k : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Q, Int.cast_abs] using hcast
      have hx_le_M : |(x : ℝ)| ≤ M ^ ((1 : ℝ) / 3) := by
        have h1 : |(x : ℝ)| ^ ((3 : ℝ)) ≤ M := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_max_left _ _
        calc |(x : ℝ)| = (|(x : ℝ)| ^ ((3 : ℝ))) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (abs_nonneg _)]; norm_num
          _ ≤ M ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hy_le_M : |(y : ℝ)| ≤ M ^ ((1 : ℝ) / 2) := by
        have h1 : |(y : ℝ)| ^ ((2 : ℝ)) ≤ M := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
          exact le_max_right _ _
        calc |(y : ℝ)| = (|(y : ℝ)| ^ ((2 : ℝ))) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul (abs_nonneg _)]; norm_num
          _ ≤ M ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hxyQ_le : (g : ℝ) * (ABC.radical (u * v * w) : ℝ) ≤ M ^ ((5 : ℝ) / 6) * Q := by
        calc (g : ℝ) * (ABC.radical (u * v * w) : ℝ) ≤ |(x : ℝ)| * |(y : ℝ)| * Q := hprod_le
          _ ≤ (M ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 2)) * Q :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hx_le_M hy_le_M (abs_nonneg _) (by positivity)) (by linarith)
          _ = M ^ ((5 : ℝ) / 6) * Q := by
              rw [← Real.rpow_add (by linarith : 0 < M)]; norm_num
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg_pos
      have hrad1 : (1 : ℝ) ≤ (ABC.radical (u * v * w) : ℝ) :=
        by exact_mod_cast ABC.Rational.Probes.radical_pos (u * v * w)
      have hM_step : M ≤ K * (M ^ ((5 : ℝ) / 6) * Q) ^ (1 + η) := by
        calc M = (g : ℝ) * (max u v : ℝ) := hMg
          _ ≤ (g : ℝ) * (K * (ABC.radical (u * v * w) : ℝ) ^ (1 + η)) :=
              mul_le_mul_of_nonneg_left habc (by positivity)
          _ = K * ((g : ℝ) * (ABC.radical (u * v * w) : ℝ) ^ (1 + η)) := by ring
          _ ≤ K * ((g : ℝ) ^ (1 + η) * (ABC.radical (u * v * w) : ℝ) ^ (1 + η)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (by simpa using Real.rpow_le_rpow_of_exponent_le hg1 (by linarith : (1 : ℝ) ≤ 1 + η))
                  (by positivity))
                (by linarith)
          _ = K * ((g : ℝ) * (ABC.radical (u * v * w) : ℝ)) ^ (1 + η) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ K * (M ^ ((5 : ℝ) / 6) * Q) ^ (1 + η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hxyQ_le (by positivity)) (by linarith)
      have hexp_M : M ≤ K ^ ((36 + 5 * ε) / 6) * Q ^ (6 + ε) := by
        have hM0 : 0 < M := by linarith
        have hQ0' : 0 < Q := by linarith
        rw [Real.mul_rpow (by positivity) hQ0'.le, ← Real.rpow_mul hM0.le] at hM_step
        have hdiv : M * (M ^ ((5 : ℝ) / 6 * (1 + η)))⁻¹ ≤ K * Q ^ (1 + η) := by
          rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hM0 _)]
          linarith
        have hsub_exp : M * (M ^ ((5 : ℝ) / 6 * (1 + η)))⁻¹ = M ^ (6 / (36 + 5 * ε)) := by
          calc M * (M ^ ((5 : ℝ) / 6 * (1 + η)))⁻¹
              = M ^ (1 : ℝ) * M ^ (-((5 : ℝ) / 6 * (1 + η))) := by
                rw [Real.rpow_one, Real.rpow_neg hM0.le]
            _ = M ^ (1 + -((5 : ℝ) / 6 * (1 + η))) := (Real.rpow_add hM0 _ _).symm
            _ = M ^ (6 / (36 + 5 * ε)) := by
                congr 1; simp only [η]; field_simp; ring
        rw [hsub_exp] at hdiv
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hdiv
          (by positivity : 0 ≤ (36 + 5 * ε) / 6)
        rw [← Real.rpow_mul hM0.le,
          show 6 / (36 + 5 * ε) * ((36 + 5 * ε) / 6) = 1 by field_simp,
          Real.rpow_one, Real.mul_rpow (by linarith) (Real.rpow_nonneg hQ0'.le _),
          ← Real.rpow_mul hQ0'.le,
          show (1 + η) * ((36 + 5 * ε) / 6) = 6 + ε by simp only [η]; field_simp; ring] at hpow
        exact hpow
      exact max_le hexp_M hRHS_ge1


/-! ## Section 3: Moderate Bad-Reduction Prime Sum and Arakelov Canonical Height Lower Bound -/


private lemma sum_factorization_mul_log_eq_log {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  have hNe : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (pow_pos (Nat.pos_of_mem_primeFactors hp) _).ne'
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod hNe]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

private lemma sum_primeFactors_log_le_log {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  rw [← sum_factorization_mul_log_eq_log hn]
  refine Finset.sum_le_sum fun p hp => ?_
  have h1 : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hOneLeFact : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast h1
  have h2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  nlinarith

private lemma fiftyseven_mul_heavy_primes_le_log {n : ℕ} (hn : n ≠ 0) :
    57 * ∑ p ∈ n.primeFactors with 56 < n.factorization p, Real.log p ≤ Real.log n := by
  rw [← sum_factorization_mul_log_eq_log hn, Finset.mul_sum]
  calc ∑ p ∈ n.primeFactors with 56 < n.factorization p, 57 * Real.log p
      ≤ ∑ p ∈ n.primeFactors with 56 < n.factorization p,
          (n.factorization p : ℝ) * Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h0 := (Finset.mem_filter.1 hp).2
        have h1 : (57 : ℝ) ≤ n.factorization p := by
          exact_mod_cast (by omega : 57 ≤ n.factorization p)
        have h2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        nlinarith
    _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private lemma prime_pow_dvd_of_dvd_six_cube_mul {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    {m z : ℤ} (hm : m ∣ 6 ^ 3) (h : (p : ℤ) ^ e ∣ m * z) : (p : ℤ) ^ e ∣ z := by
  have h6Bound : Nat.Coprime p (2 * 3) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hp Nat.prime_two).2 h2)
      ((Nat.coprime_primes hp Nat.prime_three).2 h3)
  have hc : IsCoprime ((p : ℤ) ^ e) (6 ^ 3) := by
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow e 3 h6Bound)
    exact_mod_cast this
  exact (hc.of_isCoprime_of_dvd_right hm).dvd_of_dvd_mul_left h

private lemma exists_scalingMinimal_c4_c6_model {A B : ℤ} (hAB : IsScalingMinimalForall A B) :
    ∃ x y u : ℤ, 0 < u ∧ u ≤ 6 ∧ x * u ^ 4 = -12 * A ∧ y * u ^ 6 = 108 * B ∧
      IsScalingMinimalForall x y := by
  have h2 := hAB 2 Nat.prime_two
  have h3 := hAB 3 Nat.prime_three
  norm_num at h2 h3
  obtain ⟨x, y, u, hu0, huLe6, hx, hy, hx2, hx3⟩ : ∃ x y u : ℤ, 0 < u ∧ u ≤ 6 ∧
      x * u ^ 4 = -12 * A ∧ y * u ^ 6 = 108 * B ∧ ¬ ((16 : ℤ) ∣ x ∧ (64 : ℤ) ∣ y) ∧
      ¬ ((81 : ℤ) ∣ x ∧ (729 : ℤ) ∣ y) := by
    by_cases c2 : (16 : ℤ) ∣ 12 * A ∧ (64 : ℤ) ∣ 108 * B <;>
      by_cases c3 : (81 : ℤ) ∣ 12 * A ∧ (729 : ℤ) ∣ 108 * B
    · refine ⟨-12 * A / 1296, 108 * B / 46656, 6, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [show (6 : ℤ) ^ 4 = 1296 by norm_num]; omega
      · rw [show (6 : ℤ) ^ 6 = 46656 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A / 16, 108 * B / 64, 2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · rw [show (2 : ℤ) ^ 4 = 16 by norm_num]; omega
      · rw [show (2 : ℤ) ^ 6 = 64 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A / 81, 108 * B / 729, 3, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · rw [show (3 : ℤ) ^ 4 = 81 by norm_num]; omega
      · rw [show (3 : ℤ) ^ 6 = 729 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A, 108 * B, 1, by norm_num, by norm_num, by ring, by ring, ?_, ?_⟩
      · omega
      · omega
  refine ⟨x, y, u, hu0, huLe6, hx, hy, fun p hp hxy => ?_⟩
  obtain ⟨h4, h6Bound⟩ := hxy
  by_cases hp2 : p = 2
  · subst hp2
    norm_num at h4 h6Bound
    exact hx2 ⟨h4, h6Bound⟩
  by_cases hp3 : p = 3
  · subst hp3
    norm_num at h4 h6Bound
    exact hx3 ⟨h4, h6Bound⟩
  refine hAB p hp ⟨?_, ?_⟩
  · refine prime_pow_dvd_of_dvd_six_cube_mul hp hp2 hp3 (m := -12) (by norm_num) ?_
    rw [← hx]
    exact dvd_mul_of_dvd_left h4 _
  · refine prime_pow_dvd_of_dvd_six_cube_mul hp hp2 hp3 (m := 108) (by norm_num) ?_
    rw [← hy]
    exact dvd_mul_of_dvd_left h6Bound _

private lemma log_weightedDiscrRadical_le_two_mul_sum (x k : ℤ) :
    Real.log (weightedDiscrRadical x k) ≤ 2 * ∑ p ∈ k.natAbs.primeFactors, Real.log p := by
  have hNe : ∀ p ∈ k.natAbs.primeFactors,
      (((if (p : ℤ) ∣ x then p ^ 2 else p : ℕ)) : ℝ) ≠ 0 := fun p hp => by
    have := Nat.pos_of_mem_primeFactors hp
    split_ifs
    · exact_mod_cast (pow_pos this 2).ne'
    · exact_mod_cast this.ne'
  unfold weightedDiscrRadical
  rw [Nat.cast_prod, Real.log_prod hNe, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  split_ifs
  · rw [Nat.cast_pow, Real.log_pow]
    norm_num
  · linarith

private lemma weightedDiscrRadical_pos (x k : ℤ) : 0 < weightedDiscrRadical x k := by
  unfold weightedDiscrRadical
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma sum_primeFactors_discr_split_le (A B : ℤ) (hD : negCubicDiscr A B ≠ 0) :
    ∑ p ∈ (negCubicDiscr A B).natAbs.primeFactors, Real.log p ≤
      ∑ p ∈ moderateBadPrimes A B, Real.log p + ∑ p ∈ Finset.range 5, Real.log p +
        Real.log (negCubicDiscr A B).natAbs / 57 := by
  set D := negCubicDiscr A B with hDdef
  have hn : D.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hsplit := Finset.sum_filter_add_sum_filter_not D.natAbs.primeFactors
    (fun p => 5 ≤ p ∧ padicValInt p D ≤ 56) (fun p => Real.log (p : ℝ))
  have hsplit' := Finset.sum_filter_add_sum_filter_not
    (D.natAbs.primeFactors.filter fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56))
    (fun p => p < 5) (fun p => Real.log (p : ℝ))
  have hMulLtW : ∑ p ∈ (D.natAbs.primeFactors.filter
      fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56)).filter (fun p => p < 5), Real.log (p : ℝ) ≤
        ∑ p ∈ Finset.range 5, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun p _ _ => Real.log_natCast_nonneg p
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  have hHeavyFilter : ∑ p ∈ (D.natAbs.primeFactors.filter
      fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56)).filter (fun p => ¬ p < 5), Real.log (p : ℝ) ≤
        ∑ p ∈ D.natAbs.primeFactors with 56 < D.natAbs.factorization p, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun p _ _ => Real.log_natCast_nonneg p
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨⟨hpf, hnot⟩, h5⟩ := hp
    refine ⟨hpf, ?_⟩
    have hvDeg : padicValInt p D = D.natAbs.factorization p := by
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hpf)]
      rfl
    omega
  have hh := fiftyseven_mul_heavy_primes_le_log hn
  have hModSumEq : ∑ p ∈ moderateBadPrimes A B, Real.log (p : ℝ) =
      ∑ p ∈ D.natAbs.primeFactors with 5 ≤ p ∧ padicValInt p D ≤ 56, Real.log (p : ℝ) := rfl
  rw [hModSumEq]
  linarith

private theorem hallToModerateBadPrimes_holds : HallToModerateBadPrimesProp := by
  intro hHall
  obtain ⟨C, hC⟩ := hHall 1 one_pos
  refine ⟨(Real.log 2 + 12 * Real.log 6 + Real.log (max C 1) + 14 * Real.log 432 +
    14 * ∑ p ∈ Finset.range 5, Real.log p + Real.log 31) / 14, fun A B hD hAB => ?_⟩
  obtain ⟨x, y, u, hu0, huLe6, hx, hy, hxy⟩ := exists_scalingMinimal_c4_c6_model hAB
  have hk : (x ^ 3 - y ^ 2) * u ^ 12 = -432 * negCubicDiscr A B := by
    have e : (x ^ 3 - y ^ 2) * u ^ 12 = (x * u ^ 4) ^ 3 - (y * u ^ 6) ^ 2 := by ring
    rw [e, hx, hy, negCubicDiscr]
    ring
  have hkNeZero : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact hD (by omega)
  have hH := hC x y (fun h => hkNeZero (by rw [h, sub_self])) hxy
  rw [show (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hH
  set k := x ^ 3 - y ^ 2 with hkDef
  set Q : ℝ := (weightedDiscrRadical x k : ℝ) with hQDef
  have hOneLeQ : 1 ≤ Q := by
    rw [hQDef]
    exact_mod_cast weightedDiscrRadical_pos x k
  have hOneLeQ7 : 1 ≤ Q ^ 7 := one_le_pow₀ hOneLeQ
  set C₁ := max C 1 with hC₁
  have hOneLeC1 : 1 ≤ C₁ := le_max_right _ _
  have huPosR : (0 : ℝ) < u := by exact_mod_cast hu0
  have huLe6R : (u : ℝ) ≤ 6 := by exact_mod_cast huLe6
  have hxR : |(x : ℝ)| * (u : ℝ) ^ 4 = 12 * |(A : ℝ)| := by
    have := congrArg (fun t : ℤ => |(t : ℝ)|) hx
    simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_pos huPosR, Int.cast_neg] at this
    rw [this]
    norm_num
  have hyR : |(y : ℝ)| * (u : ℝ) ^ 6 = 108 * |(B : ℝ)| := by
    have := congrArg (fun t : ℤ => |(t : ℝ)|) hy
    simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_pos huPosR] at this
    rw [this]
    norm_num
  have hu4Le : (u : ℝ) ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ huPosR.le huLe6R 4
  have hu6Le : (u : ℝ) ^ 6 ≤ 6 ^ 6 := pow_le_pow_left₀ huPosR.le huLe6R 6
  have hALeX : |(A : ℝ)| ≤ 6 ^ 4 * |(x : ℝ)| := by
    have := abs_nonneg (x : ℝ)
    have := abs_nonneg (A : ℝ)
    nlinarith
  have hBLeY : |(B : ℝ)| ≤ 6 ^ 6 * |(y : ℝ)| := by
    have := abs_nonneg (y : ℝ)
    have := abs_nonneg (B : ℝ)
    nlinarith
  have hA3 : |(A : ℝ)| ^ 3 ≤ 6 ^ 12 * |(x : ℝ)| ^ 3 := by
    calc |(A : ℝ)| ^ 3 ≤ (6 ^ 4 * |(x : ℝ)|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hALeX 3
      _ = 6 ^ 12 * |(x : ℝ)| ^ 3 := by ring
  have hB2 : (B : ℝ) ^ 2 ≤ 6 ^ 12 * (y : ℝ) ^ 2 := by
    calc (B : ℝ) ^ 2 = |(B : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (6 ^ 6 * |(y : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hBLeY 2
      _ = 6 ^ 12 * (y : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
  set M : ℝ := max (max (|(A : ℝ)| ^ 3) ((B : ℝ) ^ 2)) 2 with infinitePlaceMult_12
  have hJProp : logCurveHeight A B = Real.log M := rfl
  have hX3Le : |(x : ℝ)| ^ 3 ≤ C * Q ^ 7 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hY2Le : (y : ℝ) ^ 2 ≤ C * Q ^ 7 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hCQ7Le : C * Q ^ 7 ≤ C₁ * Q ^ 7 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hMUpper : M ≤ 2 * 6 ^ 12 * C₁ * Q ^ 7 := by
    have h1 : 1 ≤ C₁ * Q ^ 7 := one_le_mul_of_one_le_of_one_le hOneLeC1 hOneLeQ7
    refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have hRLeJ : Real.log M ≤ Real.log 2 + 12 * Real.log 6 + Real.log C₁ + 7 * Real.log Q := by
    calc Real.log M ≤ Real.log (2 * 6 ^ 12 * C₁ * Q ^ 7) :=
          Real.log_le_log (by linarith) hMUpper
      _ = Real.log 2 + 12 * Real.log 6 + Real.log C₁ + 7 * Real.log Q := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
            Real.log_pow]
          push_cast
          ring
  have hD0 : (negCubicDiscr A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hdvd : k.natAbs ∣ 432 * (negCubicDiscr A B).natAbs := by
    have : k ∣ 432 * negCubicDiscr A B := ⟨-u ^ 12, by linear_combination hk⟩
    have := Int.natAbs_dvd_natAbs.2 this
    rwa [Int.natAbs_mul] at this
  have hsub : k.natAbs.primeFactors ⊆
      (432 : ℕ).primeFactors ∪ (negCubicDiscr A B).natAbs.primeFactors := by
    rw [← Nat.primeFactors_mul (by norm_num) hD0]
    exact Nat.primeFactors_mono hdvd (by positivity)
  have hSumKLe : ∑ p ∈ k.natAbs.primeFactors, Real.log p ≤
      Real.log 432 + ∑ p ∈ (negCubicDiscr A B).natAbs.primeFactors, Real.log p := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => Real.log (p : ℝ)) fun p _ _ => Real.log_natCast_nonneg p
    have h2 := Finset.sum_union_inter (s₁ := (432 : ℕ).primeFactors)
      (s₂ := (negCubicDiscr A B).natAbs.primeFactors) (f := fun p : ℕ => Real.log (p : ℝ))
    have h3 : 0 ≤ ∑ p ∈ (432 : ℕ).primeFactors ∩ (negCubicDiscr A B).natAbs.primeFactors,
        Real.log (p : ℝ) := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have h4 := sum_primeFactors_log_le_log (n := 432) (by norm_num)
    push_cast at h4
    linarith
  have hLogQLe := log_weightedDiscrRadical_le_two_mul_sum x k
  have hSplitDiscr := sum_primeFactors_discr_split_le A B hD
  have hLogDiscrUpper : Real.log (negCubicDiscr A B).natAbs ≤ Real.log 31 + Real.log M := by
    have habs : ((negCubicDiscr A B).natAbs : ℝ) ≤ 31 * M := by
      rw [Nat.cast_natAbs, negCubicDiscr]
      push_cast
      have h1 : |(A : ℝ)| ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
            abs_add_le _ _
        _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
            norm_num
        _ ≤ 31 * M := by linarith
    have hpos : (0 : ℝ) < (negCubicDiscr A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero hD0
    calc Real.log (negCubicDiscr A B).natAbs ≤ Real.log (31 * M) := Real.log_le_log hpos habs
      _ = Real.log 31 + Real.log M := Real.log_mul (by norm_num) (by linarith)
  have hJNonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  rw [hJProp]
  linarith

private lemma not_singular_58_factorial_nsmul {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    (hR : IsScalingMinimalForall A B) (hMultComp : ModPMultComponentProp) (hL2 : ModPAdditiveComponentProp) {p : ℕ}
    (hp : p ∈ moderateBadPrimes A B) (Q : ShortPt A B) :
    ¬ HasSingularModPReduction p ((58).factorial • Q) := by
  simp only [moderateBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have hpD : (p : ℤ) ∣ negCubicDiscr A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 hpD hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (negCubicDiscr A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact hMultComp A B hD p hpp h5 hpD hA (m • Q)

private lemma not_singular_two_pow_mul_58_factorial {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    (hR : IsScalingMinimalForall A B) (hMultComp : ModPMultComponentProp) (hL2 : ModPAdditiveComponentProp) {p : ℕ}
    (hp : p ∈ moderateBadPrimes A B) (P : ShortPt A B) (c i : ℕ) :
    ¬ HasSingularModPReduction p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact not_singular_58_factorial_nsmul hD hR hMultComp hL2 hp _

private lemma nsmul_ne_zero_of_not_torsion {A B : ℤ} {P : ShortPt A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma injective_xRep_nsmul_of_not_torsion {A B : ℤ} {P : ShortPt A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma exists_arakelov_dimension_threshold (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
  have hc : 0 ≤ |C| := abs_nonneg C
  have hNPowLe : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast hNPowLe
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have hProdLt := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma linear_lower_bound_from_arakelov {a s k S r h cArak cHall J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (hkrNonneg : 0 ≤ k * r) (hJProp : 0 ≤ J) (hThresh : 1 ≤ a / 20 - |cArak| * (k * r))
    (hJNonneg : 2 * (a * |cHall|) ≤ J) (hArakIneq : a * s ≤ (k - 1) * (S * h) + cArak * k * r * J)
    (hHallIneq : J / 20 - cHall ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - cHall) ≤ a * s := mul_le_mul_of_nonneg_left hHallIneq ha
  have h2 : cArak * (k * r) * J ≤ |cArak| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self cArak) hkrNonneg) hJProp
  have h3 : J ≤ (a / 20 - |cArak| * (k * r)) * J := le_mul_of_one_le_left hJProp hThresh
  have h4 : a * cHall ≤ a * |cHall| := mul_le_mul_of_nonneg_left (le_abs_self cHall) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private theorem largeCurveSynthesis_holds : LargeCurveSynthesisProp := by
  intro hQ hF _ hMultComp hL2 hS
  obtain ⟨cArak, hCF⟩ := hF
  obtain ⟨cHall, hCS⟩ := hS
  obtain ⟨m, hm⟩ := exists_arakelov_dimension_threshold cArak
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hcinj : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with hSdef
  have hSPos : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) hSPos
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |cHall|), by positivity, ?_⟩
  intro A B hD hR hJNonneg P hP
  have hT : ∀ p ∈ moderateBadPrimes A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
      ∀ b (i : ℕ), ¬ HasSingularModPReduction p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ not_singular_two_pow_mul_58_factorial hD hR hMultComp hL2 hp P _ i⟩
  have hArakIneq := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ nsmul_ne_zero_of_not_torsion hP (hcpos b))
    (injective_xRep_nsmul_of_not_torsion hP c hcpos hcinj) (moderateBadPrimes A B) hT
  have hsum : ∑ b, canonicalHeightFn (c b • P) = S * canonicalHeightFn P := by
    rw [hSdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at hArakIneq
  have hJProp : 0 ≤ logCurveHeight A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact linear_lower_bound_from_arakelov ha hK (by positivity) hJProp hm hJNonneg hArakIneq (hCS A B hD hR)

private lemma logCurveHeight_nonneg (A B : ℤ) : 0 ≤ logCurveHeight A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma canonicalHeightFn_nonneg_of_source (hL : CanonicalHeightNonnegSourceProp) {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0)
    (P : ShortPt A B) : 0 ≤ canonicalHeightFn P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma finite_curves_below_logCurveHeight (J₀ : ℝ) : {p : ℤ × ℤ | logCurveHeight p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈Real.exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : logCurveHeight a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < Real.exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : Real.exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma eventually_pos_lower_bound_single_curve (hL : CanonicalHeightNonnegSourceProp) (hC : CanonicalNaiveDiffProp)
    (hZeroTors : CanonicalHeightZeroTorsionProp) {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : ShortPt A B, ¬ IsOfFinAddOrder P → ε ≤ canonicalHeightFn P := by
  obtain ⟨C, hDiffBound⟩ := hC
  let S : Set (ShortPt A B) := {P | ¬ IsOfFinAddOrder P ∧ canonicalHeightFn P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (shortWeierstrass A B).toAffine (1 + C * logCurveHeight A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (hDiffBound A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * logCurveHeight A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < canonicalHeightFn P := fun P hP ↦
    (canonicalHeightFn_nonneg_of_source hL hΔ P).lt_of_ne fun h ↦ hP.1 ((hZeroTors A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ canonicalHeightFn P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε hEpsLe1 hε2 P hP
  by_cases h : canonicalHeightFn P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

private theorem smallCurveNorthcottPatch_holds : SmallCurveNorthcottPatchProp := by
  intro hL hC hZeroTors hLargeCurve
  obtain ⟨c₁, J₀, hc₁, hLargeBound⟩ := hLargeCurve
  let I : Set (ℤ × ℤ) := {p | negCubicDiscr p.1 p.2 ≠ 0 ∧ logCurveHeight p.1 p.2 < J₀}
  have hI : I.Finite := (finite_curves_below_logCurveHeight J₀).subset fun p hp ↦ hp.2
  have hEvAll : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : ShortPt p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ canonicalHeightFn P :=
    hI.eventually_all.2 fun p hp ↦ eventually_pos_lower_bound_single_curve hL hC hZeroTors hp.1
  obtain ⟨m, hm, hmpos⟩ := (hEvAll.and self_mem_nhdsWithin).exists
  have hmPos : 0 < m := hmpos
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos hmPos hK), fun A B hΔ hred P hP ↦ ?_⟩
  have hJProp := logCurveHeight_nonneg A B
  by_cases hbig : J₀ ≤ logCurveHeight A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hJProp).trans (hLargeBound A B hΔ hred hbig P hP)
  · rw [not_le] at hbig
    calc min c₁ (m / max J₀ 1) * logCurveHeight A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (hbig.le.trans (le_max_left _ _)) hJProp
            (div_pos hmPos hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ canonicalHeightFn P := hm (A, B) ⟨hΔ, hbig⟩ P hP


/-! ## Section 4: Curve-Uniform Torsion Order and Cardinality Bounds -/


private lemma shortWeierstrass_isElliptic_local {A B : ℤ} (h : negCubicDiscr A B ≠ 0) :
    (shortWeierstrass A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
    simp [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma addOrderOf_le_torsion_card {A B : ℤ} (h : negCubicDiscr A B ≠ 0) {P : ShortPt A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (ShortPt A B)) := by
  have := shortWeierstrass_isElliptic_local h
  have : Finite (AddCommGroup.torsion (ShortPt A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (ShortPt A B) from hP)]
  exact addOrderOf_le_card

private lemma not_singular_nsmul_of_not_singular (hSubComp : ModPNonSingularSubgroupProp) {A B : ℤ}
    (hd : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : ShortPt A B}
    (hQ : ¬ HasSingularModPReduction p Q) (m : ℕ) : ¬ HasSingularModPReduction p (m • Q) := by
  have h0 : ¬ HasSingularModPReduction p (0 : ShortPt A B) := fun h => h
  have hneg : ¬ HasSingularModPReduction p (-Q) := by
    simpa using hSubComp A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact hSubComp A B hd p hp h5 _ _ ih hneg

private lemma not_singular_any_mul_58_factorial (hSubComp : ModPNonSingularSubgroupProp)
    (hMultComp : ModPMultComponentProp) (hL2 : ModPAdditiveComponentProp) {A B : ℤ} (hd : negCubicDiscr A B ≠ 0)
    (hr : IsScalingMinimalForall A B) {p : ℕ} (hp : p ∈ moderateBadPrimes A B) (P : ShortPt A B)
    (m : ℕ) : ¬ HasSingularModPReduction p (m • (58).factorial • P) := by
  simp only [moderateBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, hvPadicLe56⟩ := hp
  have hpDvdDiscr : (p : ℤ) ∣ negCubicDiscr A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 hpDvdDiscr hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact not_singular_nsmul_of_not_singular hSubComp hd hpp h5 h12 _
  · have hmul := hMultComp A B hd p hpp h5 hpDvdDiscr hA P
    obtain ⟨c, hc⟩ : (padicValInt p (negCubicDiscr A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (negCubicDiscr A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact not_singular_nsmul_of_not_singular hSubComp hd hpp h5 hmul _

private lemma sq_linear_le_four_pow (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma linear_mul_le_sq_linear (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma logCurveHeight_upper_of_zero_height_grid {N c j J cHall cArak S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (hJProp : 0 ≤ J) (hCf : cArak ≤ c) (hHallIneq : J / 20 - cHall ≤ S)
    (hArakIneq : N * (N - 1) / 2 * S ≤ cArak * (4 * N) * j * J) : J ≤ 20 * N * |cHall| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have hNpos : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - cHall) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - cHall) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left hHallIneq ha
      _ ≤ cArak * (4 * N) * j * J := hArakIneq
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - cHall) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - cHall)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this hNpos
  have hCs : (N - 1) / 2 * cHall ≤ (N - 1) / 2 * |cHall| :=
    mul_le_mul_of_nonneg_left (le_abs_self cHall) (by linarith)
  have hcjJNonneg : 0 ≤ c * j * J := mul_nonneg hcj hJProp
  have h3 : J / 40 ≤ (N - 1) / 2 * |cHall| := by nlinarith
  nlinarith [abs_nonneg cHall]

private theorem minimalTorsionSynthesis_holds : MinimalTorsionSynthesisProp := by
  intro hZeroTors hArak hSubComp hMultComp hL2 hModPrimes hDiff
  obtain ⟨cArak, hCf⟩ := hArak
  obtain ⟨cHall, hCs⟩ := hModPrimes
  set c : ℕ := ⌈|cArak|⌉₊ with hcCeil
  set j : ℕ := 160 * c + 2 with hjDef
  set n : ℕ := 4 ^ (j - 1) with hnDef
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [hnDef, hj1]; exact sq_linear_le_four_pow c
  set J₀ : ℝ := 20 * n * |cHall| with hJ0Def
  set R : ℕ := ⌈Real.exp J₀⌉₊ with hRDef
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (ShortPt q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases hJProp : logCurveHeight A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (addOrderOf_le_torsion_card hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hJProp
    have hExpLeR : Real.exp J₀ ≤ R := Nat.le_ceil _
    have hA3 : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have hB2 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have hAbsALeR : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have hAbsBLeR : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hAbsALeR, abs_le.mp hAbsBLeR⟩
  ·
    replace hJProp := not_le.mp hJProp
    refine le_trans ?_ (le_max_left _ _)
    set Q : ShortPt A B := (58).factorial • P with hQDef
    have hQ : IsOfFinAddOrder Q := hP.nsmul
    have hDPos : 0 < addOrderOf Q := hQ.addOrderOf_pos
    have hOrdQLe : addOrderOf Q ≤ 2 * 4 ^ j := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      let e := Fintype.equivFin (Fin j → Fin 4)
      have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
      have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
        have := (e b).isLt
        omega
      let pts : (Fin j → Fin 4) → ShortPt A B := fun b => ((e b : ℕ) + 1) • Q
      have hNe : ∀ b, pts b ≠ 0 := fun b =>
        nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
      have hinj : Function.Injective (fun b => (pts b).xRep) := by
        intro b b' hxy
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
        · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
            nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
              (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
          exact e.injective (Fin.ext (by omega))
        · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
            rw [add_nsmul]
            exact eq_neg_iff_add_eq_zero.mp h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          have := hidx b
          have := hidx b'
          omega
      have hT : ∀ p ∈ moderateBadPrimes A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ HasSingularModPReduction p ((2 ^ i) • pts b) := by
        intro p hp
        have hp' := hp
        simp only [moderateBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp'
        refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
        have he : (2 ^ i) • pts b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
          simp only [pts, hQDef, smul_smul]
          rw [mul_assoc]
        rw [he]
        exact not_singular_any_mul_58_factorial hSubComp hMultComp hL2 hd hr hp P _
      have hArakIneq := hCf A B hd j (by omega) pts hNe hinj (moderateBadPrimes A B) hT
      have hZeroNotSing : ∑ b, canonicalHeightFn (pts b) = 0 :=
        Finset.sum_eq_zero fun b _ => (hZeroTors A B hd (pts b)).2 hQ.nsmul
      rw [hZeroNotSing, mul_zero, zero_add] at hArakIneq
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [hnDef]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have hFourPowPred : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [hnDef]; push_cast; rfl
      rw [h4, hFourPowPred] at hArakIneq
      have hNLowerNat : 160 * c * j + 2 ≤ n := le_trans (linear_mul_le_sq_linear c) hnj
      have hNLowerReal : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hNLowerNat
      have hcArakLe : cArak ≤ (c : ℝ) := (le_abs_self cArak).trans (Nat.le_ceil _)
      have hJNonneg : 0 ≤ logCurveHeight A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := logCurveHeight_upper_of_zero_height_grid hNLowerReal (Nat.cast_nonneg c) (Nat.cast_nonneg j) hJNonneg hcArakLe
        (hCs A B hd hr) hArakIneq
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← hQDef, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ hOrdQLe)

private theorem doublingXMap_smul_poly {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    doublingXMap A B (c • v) = c ^ 4 • doublingXMap A B v := by
  ext k
  fin_cases k <;> simp [doublingXMap] <;> ring

private theorem doublingXMap_comp_ringHom {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : doublingXMap A B (f ∘ v) = f ∘ doublingXMap A B v := by
  ext k
  fin_cases k <;> simp [doublingXMap, map_ofNat]

private theorem iterate_doublingXMap_comp_ringHom {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (doublingXMap A B)^[i] (f ∘ v) = f ∘ (doublingXMap A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, doublingXMap_comp_ringHom]

private theorem exists_xRep_two_pow_nsmul (hD : DoublingXRepProp) {A B : ℤ} (hAB : negCubicDiscr A B ≠ 0)
    (P : ShortPt A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (doublingXMap A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, doublingXMap_smul_poly, Function.iterate_succ_apply', smul_smul]

private def iterDoublingUnivarPoly (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (doublingXMap A B)^[i] ![X, 1]

private theorem iterDoublingUnivarPoly_succ (A B : ℤ) (i : ℕ) :
    iterDoublingUnivarPoly A B (i + 1) = doublingXMap A B (iterDoublingUnivarPoly A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem eval_iterDoublingUnivarPoly (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (iterDoublingUnivarPoly A B i k).eval x = (doublingXMap A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, iterate_doublingXMap_comp_ringHom]
  rfl

private theorem natDegree_four_term_le {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem iterDoublingUnivarPoly_degree_and_lead (A B : ℤ) (i : ℕ) :
    (iterDoublingUnivarPoly A B i 0).natDegree ≤ 4 ^ i ∧ (iterDoublingUnivarPoly A B i 0).coeff (4 ^ i) = 1 ∧
      (iterDoublingUnivarPoly A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (iterDoublingUnivarPoly A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [iterDoublingUnivarPoly]
  | succ i ih =>
    obtain ⟨hu, hu1, hvDeg, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have hDegA : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have hDegB : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have hDeg2A : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have hDeg8B : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have hDegASq : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have k4 : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [iterDoublingUnivarPoly_succ]
    simp only [doublingXMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := iterDoublingUnivarPoly A B i 0
    set v := iterDoublingUnivarPoly A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hDeg2A (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 hvDeg)).trans (by omega)
    have t3 : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hDeg8B hu)
        (natDegree_pow_le_of_le 3 hvDeg)).trans (by omega)
    have t4 : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le hDegASq (natDegree_pow_le_of_le 4 hvDeg)).trans (by omega)
    have w2 : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hDegA hu)
        (natDegree_pow_le_of_le 2 hvDeg)).trans (by omega)
    have w3 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le hDegB (natDegree_pow_le_of_le 3 hvDeg)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (w2.trans (by omega))) (w3.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (w2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (w3.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le k4 hvDeg).trans (by omega)
    have hCoeff4v : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨natDegree_four_term_le t1 (t2.trans (by omega)) (t3.trans (by omega))
      (t4.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (t3.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (t4.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, hCoeff4v, hw1]
      ring

private def twoPowerCollisionPoly (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  iterDoublingUnivarPoly A B b 0 * iterDoublingUnivarPoly A B a 1 - iterDoublingUnivarPoly A B b 1 * iterDoublingUnivarPoly A B a 0

private theorem natDegree_twoPowerCollisionPoly_le (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (twoPowerCollisionPoly A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := iterDoublingUnivarPoly_degree_and_lead A B a
  obtain ⟨hub, -, hvb, -⟩ := iterDoublingUnivarPoly_degree_and_lead A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le hub hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem twoPowerCollisionPoly_ne_zero (A B : ℤ) {a b : ℕ} (hab : a < b) :
    twoPowerCollisionPoly A B a b ≠ 0 := by
  obtain ⟨hua, hua1, hva, hva1⟩ := iterDoublingUnivarPoly_degree_and_lead A B a
  obtain ⟨hub, hub1, hvb, hvb1⟩ := iterDoublingUnivarPoly_degree_and_lead A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [twoPowerCollisionPoly, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le hub hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    hub1, hva1, hvb1, hua1] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem eval_twoPowerCollisionPoly_eq_zero_of_eq (hD : DoublingXRepProp) {A B : ℤ} (hAB : negCubicDiscr A B ≠ 0)
    {x y : ℚ} (h : (shortWeierstrass A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : ShortPt A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (twoPowerCollisionPoly A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := exists_xRep_two_pow_nsmul hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, htb⟩ := exists_xRep_two_pow_nsmul hD hAB (Affine.Point.some x y h) b
  rw [hab, htb, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [twoPowerCollisionPoly, eval_sub, eval_mul, eval_iterDoublingUnivarPoly]
  have hm : t * ((doublingXMap A B)^[b] ![x, 1] 0 * (doublingXMap A B)^[a] ![x, 1] 1 -
      (doublingXMap A B)^[b] ![x, 1] 1 * (doublingXMap A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (doublingXMap A B)^[a] ![x, 1] 1 * h0 - (doublingXMap A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem exists_two_pow_nsmul_collision {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def pointXSignCode {A B : ℤ} : ShortPt A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem pointXSignCode_injective {A B : ℤ} :
    Function.Injective (pointXSignCode (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointXSignCode] at h
  · simp [pointXSignCode] at h
  · simp only [pointXSignCode, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, shortWeierstrass] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

private theorem orderToCardTorsion_holds : OrderToCardTorsionProp := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set pairIdx := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ab => ab.1 < ab.2)
  set xs : Finset ℚ := pairIdx.biUnion fun ab => (twoPowerCollisionPoly A B ab.1 ab.2).roots.toFinset
  have hmaps : Set.MapsTo pointXSignCode (s : Set (ShortPt A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have hPTors := hs P hP
    obtain ⟨a, b, hab, hbLeN, he⟩ := exists_two_pow_nsmul_collision hPTors (hN A B hAB P hPTors)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [pairIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (twoPowerCollisionPoly_ne_zero A B hab)]
        exact eval_twoPowerCollisionPoly_eq_zero_of_eq hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ ab ∈ pairIdx, (twoPowerCollisionPoly A B ab.1 ab.2).roots.toFinset.card
        ≤ ∑ _ab ∈ pairIdx, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun ab hab => ?_
          simp only [pairIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((natDegree_twoPowerCollisionPoly_le A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = pairIdx.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps pointXSignCode_injective.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

/-! ## Section 5: Exported Canonical Height Lower Bound and Uniform Torsion Finiteness -/

private lemma canonicalHeightNonnegSource_holds : CanonicalHeightNonnegSourceProp := by
  intro A B hΔ P
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law (shortWeierstrass A B).toAffine
  have h0 : (0 : ShortPt A B).naiveHeight = 0 := by
    simp [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
  have ht := SingleFold.QuadraticLimit.tendsto_sequence
    WeierstrassCurve.Affine.Point.naiveHeight C h0 hC P
  have hfun : (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) =
      SingleFold.QuadraticLimit.sequence WeierstrassCurve.Affine.Point.naiveHeight P := by
    funext m
    simp [SingleFold.QuadraticLimit.sequence, div_eq_inv_mul, inv_pow]
  rwa [hfun]

private lemma canonicalNaiveDiff_holds : CanonicalNaiveDiffProp := by
  obtain ⟨C, _, hC⟩ := shortWeierstrass_canonicalHeight_sub_naiveHeight_le
  exact ⟨C, hC⟩

private lemma canonicalHeightZsmul_holds : CanonicalHeightZsmulProp :=
  fun _ _ hΔ P n => shortWeierstrass_canonicalHeight_zsmul hΔ P n

private lemma canonicalHeightZeroTorsion_holds : CanonicalHeightZeroTorsionProp :=
  fun _ _ hΔ P => shortWeierstrass_canonicalHeight_eq_zero_iff hΔ P

private lemma generalTorsionOrderBound_holds
    (hMin : MinimalTorsionOrderBoundProp) : GeneralTorsionOrderBoundProp := by
  obtain ⟨N, hN⟩ := hMin
  refine ⟨N, fun A B hΔ P hP => ?_⟩
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  obtain ⟨A', B', C, hΔ', hmin', hCW⟩ :=
    exists_scalingMinimal_shortWeierstrass (shortWeierstrass A B)
  let e : (shortWeierstrass A B).toAffine.Point ≃+ (shortWeierstrass A' B').toAffine.Point :=
    hCW ▸ varChangePointEquiv (shortWeierstrass A B) C
  have hord : addOrderOf (e P) = addOrderOf P := e.addOrderOf_eq P
  rw [← hord]
  exact hN A' B' hΔ' ((isScalingMinimal_iff_forall A' B').mp hmin') (e P)
    (e.toAddMonoidHom.isOfFinAddOrder hP)

/-- **Lang's Canonical Height Lower Bound on Scaling-Minimal Short Weierstrass Models over `ℚ`**:
there exists an absolute constant `c > 0` such that every non-torsion rational point `P` on any
scaling-minimal model `shortWeierstrass A B` (`4 A³ + 27 B² ≠ 0`) satisfies
`c * logCurveHeight A B ≤ ellipticCanonicalHeight (shortWeierstrass A B) P`. -/
theorem shortWeierstrass_canonicalHeight_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ P : (shortWeierstrass A B).toAffine.Point, ¬ IsOfFinAddOrder P →
        c * logCurveHeight A B ≤ ellipticCanonicalHeight (shortWeierstrass A B) P := by
  have hLoc := valToModPComponent_holds valNonSingularSubgroup_holds
    (subgroupToMultComponent_holds valNonSingularSubgroup_holds)
    (subgroupToAdditiveComponent_holds valNonSingularSubgroup_holds)
  have hModPrimes := hallToModerateBadPrimes_holds scalingMinimalHall_holds
  have hLarge := largeCurveSynthesis_holds
    canonicalHeightZsmul_holds
    shortWeierstrass_arakelov_bad_prime_bound
    hLoc.1 hLoc.2.1 hLoc.2.2 hModPrimes
  obtain ⟨c, hc, hAll⟩ := smallCurveNorthcottPatch_holds
    canonicalHeightNonnegSource_holds
    canonicalNaiveDiff_holds
    canonicalHeightZeroTorsion_holds
    hLarge
  exact ⟨c, hc, fun A B hΔ hmin P hP =>
    hAll A B hΔ ((isScalingMinimal_iff_forall A B).mp hmin) P hP⟩

/-- **Uniform Torsion Cardinality Bound across Short Weierstrass Elliptic Curves over `ℚ`**:
there exists an absolute constant `N₀ ≥ 1` such that on every short Weierstrass curve
`shortWeierstrass A B` (`4 A³ + 27 B² ≠ 0`), every finite set of torsion rational points has
cardinality at most `N₀`. -/
theorem shortWeierstrass_torsion_card_bound :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 →
      ∀ s : Finset (shortWeierstrass A B).toAffine.Point,
        (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N₀ := by
  have hLoc := valToModPComponent_holds valNonSingularSubgroup_holds
    (subgroupToMultComponent_holds valNonSingularSubgroup_holds)
    (subgroupToAdditiveComponent_holds valNonSingularSubgroup_holds)
  have hModPrimes := hallToModerateBadPrimes_holds scalingMinimalHall_holds
  have hMinOrd := minimalTorsionSynthesis_holds
    canonicalHeightZeroTorsion_holds
    shortWeierstrass_arakelov_bad_prime_bound
    hLoc.1 hLoc.2.1 hLoc.2.2 hModPrimes
    canonicalNaiveDiff_holds
  obtain ⟨N₀, hN₀⟩ := orderToCardTorsion_holds
    shortWeierstrass_xRep_two_nsmul
    (generalTorsionOrderBound_holds hMinOrd)
  refine ⟨max N₀ 1, le_max_right _ _, fun A B hΔ s hs => (hN₀ A B hΔ s hs).trans (le_max_left _ _)⟩

end TruthMines.Results.PlaneCubicCampana.WeierstrassFibre
