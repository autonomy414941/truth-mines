-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.
Portions of Section 1 (`varChangePointEquiv`, adapted from
`projects/02-sharp-mordell-faltings-bmy/src/P/SzpiroConjecture/CanonicalHeightBounds/AddEquivOfBijective.lean`)
are derived from `https://github.com/AndrewVSutherland/alpoge-anon-claude`
(Copyright 2026 Levent Alpöge; Copyright 2026 Andrew V. Sutherland),
licensed under the Apache License, Version 2.0.

# Unramified `2`-Descent Halving Fields and Sub-Logarithmic Elliptic Rank Helper over `ℚ`

Internal helper module for `TruthMines.DelPezzoDegreeOne` (used by `UniformWeierstrassPoints.lean`)
establishing the `2`-descent rank and weak Mordell–Weil bound `elliptic_rank_le_rpow_conductor`
over `ℚ` from the bounded-degree unramified field-counting input
`UnramifiedFieldCount.card_subfields_unramified_outside_le_rpow` (derived from
`statements/ClassGroupsAndFields.lean`, project 11 of `AndrewVSutherland/alpoge-anon-claude`,
Apache-2.0). Externally, sub-logarithmic elliptic rank growth `rank E(ℚ) = o(log N_E)` was studied
conditionally under GRH/BSD by Mestre (1986), Brumer (1992; proved unconditionally in positive
characteristic `> 3`), and Heath-Brown (1998), and stated as Conjecture 1.1 in Glas–Hochfilzer
(`arXiv:2401.04759v1`); unconditionally, Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao
(*J. Amer. Math. Soc.* **33**(4) (2020), 1087–1099 / `arXiv:1701.02458`, Theorem 1.2(b)) proved
`rank E(ℚ) ≤ (0.2784... + ε) log₂ |Disc(E)| + O_ε(1)`, and Goel (`hexagon:2612.01114v1`, Theorem A)
established the general sub-logarithmic Selmer and algebraic rank bound for abelian varieties over
number fields building on `ClassGroupsAndFields`:

1. **Variable-Change Group Isomorphism, Scaling-Minimal Short Models & Conductor Radical**:
   Constructs `varChangePointEquiv : W.toAffine.Point ≃+ (C • W).toAffine.Point` for arbitrary
   Weierstrass variable changes, reduces every elliptic curve `W : WeierstrassCurve ℚ`
   (`[W.IsElliptic]`) via an explicit `VariableChange ℚ` to a scaling-minimal integral short
   Weierstrass model `shortWeierstrass A B` (`y² = x³ + A x + B`), defines the
   `VariableChange ℚ`-invariant bad-reduction set `ellipticBadPlacesRat W` and squarefree conductor
   radical `ellipticConductorRadical W = ∏_{v ∈ ellipticBadPlacesRat W} N(v)` via Mathlib's native
   DVR minimal-model predicate `WeierstrassCurve.HasGoodReduction`, and proves that every prime
   `p ≥ 5` dividing `4 A³ + 27 B²` divides `ellipticConductorRadical (shortWeierstrass A B)`.
2. **Classical `(x - e_i)` `2`-Descent into Unramified Degree-`≤ 6` Subfields of `ℂ`**:
   Maps each rational point `P ∈ (shortWeierstrass A B).toAffine.Point` across the three distinct
   complex `2`-torsion roots `e_0, e_1, e_2` of `X³ + A X + B` to the triple of subfields
   `ℚ(e_i, √(δ_i(P))) ⊆ ℂ` of degree `≤ 6`, proves via Dedekind's relative different ideal that
   each `ℚ(e_i, √(δ_i(P)))` is unramified outside `6 * ellipticConductorRadical W`, proves Kummer
   squareclass uniqueness and `2`-descent multiplicativity modulo `(ℚ(e_i)^×)²`, and halves every
   non-`2`-torsion kernel element via polynomial interpolation over `ℚ` to show each fibre over the
   subfield triple meets at most `4` cosets of `2 E(ℚ)`.
3. **Unconditional Mordell–Weil Theorem & Sub-Logarithmic Rank Growth (`o(log rad(N_W))`)**:
   Combines the finite `2`-descent cover with `UnramifiedFieldCount.card_subfields_unramified_outside_le_rpow`,
   Néron–Tate canonical height descent (`SingleFold.QuadraticLimit`, `SingleFold.HeightDescent`),
   and `Module.finrank ℤ` torsion-quotient invariance to establish unconditionally for every
   `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`):
   - `AddGroup.FG W.toAffine.Point`,
   - `((doubleRange W.toAffine.Point).index : ℝ) ≤ C₁ * (ellipticConductorRadical W : ℝ) ^ ε`,
   - `(Module.finrank ℤ W.toAffine.Point : ℝ) ≤ ε * Real.log (ellipticConductorRadical W : ℝ) + C₂`.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
import TruthMines.Core.NumberTheory.SingleFold.Rank
import TruthMines.DelPezzoDegreeOne.WeierstrassFibre.UnramifiedFieldCount

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial nonZeroDivisors
open NumberField Polynomial WeierstrassCurve Filter Topology
open TruthMines.Core
open TruthMines.Core.NumberTheory

set_option linter.style.haveILetI false

namespace TruthMines.DelPezzoDegreeOne.WeierstrassFibre

/-!
# Explicit 2-Descent Halving Fields and Sub-Logarithmic Rank Helper for Elliptic Fibres

Internal helper module for `TruthMines.DelPezzoDegreeOne` bounding the Mordell–Weil rank of a
rational Weierstrass elliptic curve `W / ℚ` by `O_ε((rad N_W)^ε)` via explicit cubic-splitting
`2`-descent halving fields of degree `≤ 6` and `UnramifiedFieldCount` (adapted from
`ClassGroupsAndFields` / `UnramifiedOutsideWith` in `AndrewVSutherland/alpoge-anon-claude`,
Apache-2.0; compare also Goel, `hexagon:2612.01114v1`). Used internally to control vertical
(`w = 1`) smooth elliptic fibres on smooth del Pezzo surfaces of degree `1`.
-/

/-- Integral short Weierstrass curve `y² = x³ + A x + B` over `ℚ` (`A, B : ℤ`). -/
def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, A, B⟩

/-- Negated cubic discriminant `4 A³ + 27 B²` of `X³ + A X + B`, satisfying
`(shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ)`. -/
def negCubicDiscr (A B : ℤ) : ℤ :=
  4 * A ^ 3 + 27 * B ^ 2

/-- Global scaling-minimality of an integral short Weierstrass pair `(A, B) ∈ ℤ²`:
no prime `p` satisfies `p⁴ ∣ A` and `p⁶ ∣ B`. -/
def IsScalingMinimal (A B : ℤ) : Prop :=
  ¬∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B

private lemma shortWeierstrass_c₄ (A B : ℤ) :
    (shortWeierstrass A B).c₄ = (-48 * A : ℤ) := by
  simp only [shortWeierstrass, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  push_cast
  ring

private lemma shortWeierstrass_c₆ (A B : ℤ) :
    (shortWeierstrass A B).c₆ = (-864 * B : ℤ) := by
  simp only [shortWeierstrass, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  push_cast
  ring

lemma shortWeierstrass_Δ (A B : ℤ) :
    (shortWeierstrass A B).Δ = (-16 * negCubicDiscr A B : ℤ) := by
  simp only [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

lemma shortWeierstrass_isElliptic {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) :
    (shortWeierstrass A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortWeierstrass_Δ]
  exact_mod_cast mul_ne_zero (by decide : (-16 : ℤ) ≠ 0) hΔ

section VariableChangeEquiv

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def varChangeX (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def varChangeY (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma varChange_evalEval_polynomial (x y : F) :
    (C • W).toAffine.polynomial.evalEval (varChangeX C x) (varChangeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, varChangeX, varChangeY]
  ring

private lemma varChange_evalEval_polynomialX (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (varChangeX C x) (varChangeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄, varChangeX, varChangeY]
  ring

private lemma varChange_evalEval_polynomialY (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (varChangeX C x) (varChangeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, varChangeX, varChangeY]
  ring

private lemma varChange_equation_iff (x y : F) :
    (C • W).toAffine.Equation (varChangeX C x) (varChangeY C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, varChange_evalEval_polynomial, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma varChange_nonsingular_iff (x y : F) :
    (C • W).toAffine.Nonsingular (varChangeX C x) (varChangeY C x y) ↔
      W.toAffine.Nonsingular x y := by
  have hv : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, varChange_equation_iff,
    varChange_evalEval_polynomialX, varChange_evalEval_polynomialY]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ hv) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hv) hY)

private lemma varChangeX_inj {x₁ x₂ : F} (h : varChangeX C x₁ = varChangeX C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma varChangeY_inj {x y₁ y₂ : F}
    (h : varChangeY C x y₁ = varChangeY C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma varChange_negY (x y : F) :
    (C • W).toAffine.negY (varChangeX C x) (varChangeY C x y) =
      varChangeY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, varChangeX, varChangeY]
  ring

private lemma varChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (varChangeX C x₁) (varChangeX C x₂)
        (varChangeY C x₁ y₁) (varChangeY C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hv : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : varChangeY C x₁ y₁ ≠
        (C • W).toAffine.negY (varChangeX C x₁) (varChangeY C x₁ y₁) := by
      rw [varChange_negY]
      exact fun h => hy (varChangeY_inj C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, varChange_negY]
    have hden : varChangeY C x₁ y₁ - varChangeY C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [varChangeY]; ring
    have hnum : 3 * varChangeX C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * varChangeX C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * varChangeY C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        varChangeX, varChangeY]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : varChangeX C x₁ ≠ varChangeX C x₂ := fun h => hx (varChangeX_inj C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : varChangeX C x₁ - varChangeX C x₂ = ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [varChangeX]; ring
    have hnum : varChangeY C x₁ y₁ - varChangeY C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [varChangeY]; ring
    rw [hden, hnum]
    field_simp

private lemma varChange_addX (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (varChangeX C x₁) (varChangeX C x₂) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      varChangeX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, varChangeX]
  ring

private lemma varChange_addY (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (varChangeX C x₁) (varChangeX C x₂)
        (varChangeY C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      varChangeY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, varChangeX, varChangeY]
  ring

private def varChangePointFun : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((varChange_nonsingular_iff W C x y).mpr h)

private lemma varChangePointFun_add [DecidableEq F] (P Q : W.toAffine.Point) :
    varChangePointFun W C (P + Q) = varChangePointFun W C P + varChangePointFun W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show varChangePointFun W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (varChangeX C) hxy.1) ?_).symm
    rw [varChange_negY, hxy.2, hxy.1]
  · have hxy' : ¬(varChangeX C x₁ = varChangeX C x₂ ∧ varChangeY C x₁ y₁ =
        (C • W).toAffine.negY (varChangeX C x₂) (varChangeY C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := varChangeX_inj C hx
      rw [varChange_negY] at hy
      exact hxy ⟨rfl, varChangeY_inj C hy⟩
    show varChangePointFun W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, varChange_slope W C h₁.1 h₂.1 hxy, varChange_addX, varChange_addY]
    exact ⟨rfl, rfl⟩

private lemma varChangePointFun_bijective :
    Function.Bijective (varChangePointFun W C) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · exact absurd h.symm (Affine.Point.some_ne_zero _)
    · exact absurd h (Affine.Point.some_ne_zero _)
    · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
      rw [Affine.Point.some.injEq] at h'
      obtain rfl := varChangeX_inj C h'.1
      obtain rfl := varChangeY_inj C h'.2
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
    have hX : varChangeX C ((C.u : F) ^ 2 * x' + C.r) = x' := by
      simp only [varChangeX]
      linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
    have hY : varChangeY C ((C.u : F) ^ 2 * x' + C.r)
        ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
      simp only [varChangeY]
      linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
        ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
    refine ⟨.some _ _ ((varChange_nonsingular_iff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨hX, hY⟩

private def varChangeAddHom [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := varChangePointFun W C
  map_zero' := rfl
  map_add' := varChangePointFun_add W C

/-- Additive group isomorphism `W(F) ≃+ (C • W)(F)` induced by a Weierstrass variable change `C`. -/
def varChangePointEquiv [DecidableEq F] :
    W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  AddEquiv.ofBijective (varChangeAddHom W C) (varChangePointFun_bijective W C)

lemma varChangePointEquiv_some [DecidableEq F] {x y : F} (h : W.toAffine.Nonsingular x y) :
    varChangePointEquiv W C (.some x y h) =
      .some (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
        (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t))
        ((varChange_nonsingular_iff W C x y).mpr h) := by
  change varChangePointFun W C (.some x y h) = _
  rfl

end VariableChangeEquiv

/-- Canonical discrete valuation subring of `ℚ` at a finite place `v : FinitePlace ℚ`. -/
abbrev ratPlaceDVR (v : FinitePlace ℚ) : Type _ :=
  (v.maximalIdeal.valuation ℚ).valuationSubring

noncomputable instance instNontrivialValueGroupRatPlace (v : FinitePlace ℚ) :
    Nontrivial (MonoidWithZeroHom.valueGroup (v.maximalIdeal.valuation ℚ).toMonoidWithZeroHom) := by
  let p := v.maximalIdeal
  let π := (p.valuation_exists_uniformizer ℚ).choose
  have hπ : p.valuation ℚ π = ↑(Multiplicative.ofAdd (-1 : ℤ)) :=
    (p.valuation_exists_uniformizer ℚ).choose_spec
  rw [Subgroup.nontrivial_iff_exists_ne_one]
  refine ⟨Units.mk0 (p.valuation ℚ π) (by simp [hπ]),
    MonoidWithZeroHom.mem_valueGroup _ ⟨π, rfl⟩, ?_⟩
  simpa [hπ] using not_eq_of_beq_eq_false rfl

noncomputable instance instIsDiscreteValuationRingRatPlaceDVR (v : FinitePlace ℚ) :
    IsDiscreteValuationRing (ratPlaceDVR v) :=
  Valuation.valuationSubring_isDiscreteValuationRing (v.maximalIdeal.valuation ℚ)

private lemma ratPlaceDVR_lift_iff (v : FinitePlace ℚ) (x : ℚ) :
    (∃ r : ratPlaceDVR v, algebraMap (ratPlaceDVR v) ℚ r = x) ↔ v x ≤ 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact (heightOne_valuation_le_one_iff_finitePlace_le_one v (r : ℚ)).mp r.2
  · intro hx
    exact ⟨⟨x, (heightOne_valuation_le_one_iff_finitePlace_le_one v x).mpr hx⟩, rfl⟩

private lemma ratPlaceDVR_val_le_one_iff (v : FinitePlace ℚ) (x : ℚ) :
    (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ x ≤ 1 ↔ v x ≤ 1 := by
  have hsub :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := ratPlaceDVR v) (K := ℚ)
  have hmem :
      x ∈ ((IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ).valuationSubring ↔
        x ∈ (v.maximalIdeal.valuation ℚ).valuationSubring := by
    change x ∈ ((IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ).valuationSubring.toSubring ↔
      x ∈ (v.maximalIdeal.valuation ℚ).valuationSubring.toSubring
    rw [← hsub]
    constructor
    · rintro ⟨r, _, rfl⟩; exact r.2
    · intro hx; exact ⟨⟨x, hx⟩, Subring.mem_top _, rfl⟩
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff] at hmem
  exact hmem.trans (heightOne_valuation_le_one_iff_finitePlace_le_one v x)

private lemma ratPlaceDVR_val_le_iff (v : FinitePlace ℚ) {x y : ℚ} (hy : y ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ x ≤
      (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ y ↔
        v x ≤ v y := by
  let val := (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ
  have hvy_ne : val y ≠ 0 := (Valuation.ne_zero_iff val).mpr hy
  have hvy_pos : 0 < v y := FinitePlace.pos_iff.mpr hy
  have h1 : val x ≤ val y ↔ val (x / y) ≤ 1 := by
    rw [map_div₀]
    obtain ⟨gy, hgy⟩ := WithZero.ne_zero_iff_exists.mp hvy_ne
    by_cases hx : x = 0
    · subst hx; simp
    · have hvx_ne : val x ≠ 0 := (Valuation.ne_zero_iff val).mpr hx
      obtain ⟨gx, hgx⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
      rw [← hgx, ← hgy, ← WithZero.coe_div, ← WithZero.coe_one,
        WithZero.coe_le_coe, WithZero.coe_le_coe, div_le_one']
  rw [h1, ratPlaceDVR_val_le_one_iff, map_div₀, div_le_one hvy_pos]

private lemma ratPlaceDVR_val_eq_one_iff (v : FinitePlace ℚ) {x : ℚ} (hx : x ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ x = 1 ↔ v x = 1 := by
  have hle := ratPlaceDVR_val_le_one_iff v x
  have hge :
      (1 : WithZero (Multiplicative ℤ)) ≤
        (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ x ↔ 1 ≤ v x := by
    have h := ratPlaceDVR_val_le_iff v (x := 1) hx
    simpa using h
  exact ⟨fun h => le_antisymm (hle.mp h.le) (hge.mp h.ge),
    fun h => le_antisymm (hle.mpr h.le) (hge.mpr h.ge)⟩

private lemma minimal_Δ_ne_zero_rat (v : FinitePlace ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (W.minimal (ratPlaceDVR v)).Δ ≠ 0 := by
  let C_min := (W.exists_isMinimal (ratPlaceDVR v)).choose
  change (C_min • W).Δ ≠ 0
  exact (C_min • W).isUnit_Δ.ne_zero

private lemma finitePlace_le_of_isIntegral_rat (v : FinitePlace ℚ)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ)
    (hInt : (C • W).IsIntegral (ratPlaceDVR v)) :
    v (C • W).Δ ≤ v (W.minimal (ratPlaceDVR v)).Δ := by
  let R_v := ratPlaceDVR v
  let C_min : WeierstrassCurve.VariableChange ℚ := (W.exists_isMinimal R_v).choose
  have hW_min_eq : W.minimal R_v = C_min • W := rfl
  have hMin : (W.minimal R_v).IsMinimal R_v := inferInstance
  have hrel : C • W = (C * C_min⁻¹) • (W.minimal R_v) := by
    rw [hW_min_eq, mul_smul, inv_smul_smul]
  have hInt' : ((C * C_min⁻¹) • (W.minimal R_v)).IsIntegral R_v := hrel ▸ hInt
  have hmax := @hMin.val_Δ_maximal.2 (C * C_min⁻¹) hInt'
  have hnot_lt :
      ¬ (WeierstrassCurve.valuation_Δ_aux R_v
            ((1 : WeierstrassCurve.VariableChange ℚ) • W.minimal R_v) <
          WeierstrassCurve.valuation_Δ_aux R_v ((C * C_min⁻¹) • W.minimal R_v)) := by
    intro hlt
    exact not_le_of_gt hlt (hmax hlt.le)
  rw [one_smul, ← hrel] at hnot_lt
  have hge :
      (WeierstrassCurve.valuation_Δ_aux R_v (C • W)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R_v (W.minimal R_v)).1 :=
    Subtype.coe_le_coe.mpr (le_of_not_gt hnot_lt)
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hInt),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge
  exact (ratPlaceDVR_val_le_iff v (minimal_Δ_ne_zero_rat v W)).mp hge

private lemma hasGoodReduction_minimal_smul_rat_iff (v : FinitePlace ℚ)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ) :
    ((C • W).minimal (ratPlaceDVR v)).HasGoodReduction (ratPlaceDVR v) ↔
      (W.minimal (ratPlaceDVR v)).HasGoodReduction (ratPlaceDVR v) := by
  let R_v := ratPlaceDVR v
  let C₁ := ((C • W).exists_isMinimal R_v).choose
  let C₂ := (W.exists_isMinimal R_v).choose
  have hM₁ : (W.minimal R_v).IsMinimal R_v := inferInstance
  have hM₂ : ((C • W).minimal R_v).IsMinimal R_v := inferInstance
  have h1 : v ((C • W).minimal R_v).Δ ≤ v (W.minimal R_v).Δ := by
    have heq : (C • W).minimal R_v = (C₁ * C) • W := by
      change C₁ • (C • W) = (C₁ * C) • W; rw [mul_smul]
    have hInt : ((C₁ * C) • W).IsIntegral R_v := by rw [← heq]; infer_instance
    simpa [heq] using finitePlace_le_of_isIntegral_rat v W (C₁ * C) hInt
  have h2 : v (W.minimal R_v).Δ ≤ v ((C • W).minimal R_v).Δ := by
    have heq : W.minimal R_v = (C₂ * C⁻¹) • (C • W) := by
      change C₂ • W = (C₂ * C⁻¹) • (C • W); rw [mul_smul, inv_smul_smul]
    have hInt : ((C₂ * C⁻¹) • (C • W)).IsIntegral R_v := by rw [← heq]; infer_instance
    simpa [heq] using finitePlace_le_of_isIntegral_rat v (C • W) (C₂ * C⁻¹) hInt
  have hv_eq : v ((C • W).minimal R_v).Δ = v (W.minimal R_v).Δ := le_antisymm h1 h2
  rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff,
    ratPlaceDVR_val_eq_one_iff v (minimal_Δ_ne_zero_rat v (C • W)),
    ratPlaceDVR_val_eq_one_iff v (minimal_Δ_ne_zero_rat v W)]
  exact ⟨fun ⟨_, h⟩ => ⟨hM₁, hv_eq ▸ h⟩, fun ⟨_, h⟩ => ⟨hM₂, hv_eq.symm ▸ h⟩⟩

private def ratIntegralScale (W : WeierstrassCurve ℚ) : WeierstrassCurve.VariableChange ℚ :=
  let D : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  ⟨Units.mk0 ((D : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')), 0, 0, 0⟩

private lemma ratIntegralScale_isIntegral (W : WeierstrassCurve ℚ) (v : FinitePlace ℚ) :
    ((ratIntegralScale W • W).IsIntegral (ratPlaceDVR v)) := by
  let D : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hint_z : ∀ z : ℤ, v (z : ℚ) ≤ 1 := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [finitePlace_le_one_iff_ordPlace_nonneg v (Int.cast_ne_zero.mpr hz)]
      exact ordPlace_intCast_nonneg v hz
  have hdvd_int : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ D → v ((D : ℚ) ^ k * q) ≤ 1 := by
    intro q k hk ⟨m, hm⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hD_eq : (D : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hq : (D : ℚ) ^ (k' + 1) * q = (((D : ℤ) ^ k' * (m : ℤ) * q.num : ℤ) : ℚ) := by
      push_cast
      calc (D : ℚ) ^ (k' + 1) * q
          = (D : ℚ) ^ k' * ((D : ℚ) * q) := by rw [pow_succ]; ring
        _ = (D : ℚ) ^ k' * ((m : ℚ) * (q * (q.den : ℚ))) := by rw [hD_eq]; ring
        _ = (D : ℚ) ^ k' * (m : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]; ring
    rw [hq]
    exact hint_z _
  apply WeierstrassCurve.isIntegral_of_exists_lift (ratPlaceDVR v)
  · rw [ratPlaceDVR_lift_iff]
    simpa [ratIntegralScale, D, WeierstrassCurve.variableChange_a₁] using
      hdvd_int W.a₁ 1 le_rfl ⟨W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp only [D]; ring⟩
  · rw [ratPlaceDVR_lift_iff]
    simpa [ratIntegralScale, D, WeierstrassCurve.variableChange_a₂] using
      hdvd_int W.a₂ 2 (by omega) ⟨W.a₁.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp only [D]; ring⟩
  · rw [ratPlaceDVR_lift_iff]
    simpa [ratIntegralScale, D, WeierstrassCurve.variableChange_a₃] using
      hdvd_int W.a₃ 3 (by omega) ⟨W.a₁.den * W.a₂.den * W.a₄.den * W.a₆.den, by dsimp only [D]; ring⟩
  · rw [ratPlaceDVR_lift_iff]
    simpa [ratIntegralScale, D, WeierstrassCurve.variableChange_a₄] using
      hdvd_int W.a₄ 4 (by omega) ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₆.den, by dsimp only [D]; ring⟩
  · rw [ratPlaceDVR_lift_iff]
    simpa [ratIntegralScale, D, WeierstrassCurve.variableChange_a₆] using
      hdvd_int W.a₆ 6 (by omega) ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den, by dsimp only [D]; ring⟩

/-- Finite set of finite places of `ℚ` at which `W` has bad reduction (i.e., its local minimal
Weierstrass model over `ratPlaceDVR v` does not satisfy `WeierstrassCurve.HasGoodReduction`). -/
def ellipticBadPlacesRat (W : WeierstrassCurve ℚ) [W.IsElliptic] : Finset (FinitePlace ℚ) :=
  let C := ratIntegralScale W
  (sUnitSupport (C • W).Δ (C • W).isUnit_Δ.ne_zero).filter fun v =>
    ¬ (W.minimal (ratPlaceDVR v)).HasGoodReduction (ratPlaceDVR v)

lemma mem_ellipticBadPlacesRat_iff (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : FinitePlace ℚ) :
    v ∈ ellipticBadPlacesRat W ↔
      ¬ (W.minimal (ratPlaceDVR v)).HasGoodReduction (ratPlaceDVR v) := by
  unfold ellipticBadPlacesRat
  dsimp only
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hbad => ⟨?_, hbad⟩⟩
  by_contra hnot
  have hv1 : v (ratIntegralScale W • W).Δ = 1 := by_contra fun hne =>
    hnot ((mem_sUnitSupport_iff (ratIntegralScale W • W).isUnit_Δ.ne_zero v).mpr hne)
  have hge1 : (1 : ℝ) ≤ v (W.minimal (ratPlaceDVR v)).Δ := by
    rw [← hv1]
    exact finitePlace_le_of_isIntegral_rat v W (ratIntegralScale W) (ratIntegralScale_isIntegral W v)
  have hle1 : v (W.minimal (ratPlaceDVR v)).Δ ≤ 1 := by
    rw [← ratPlaceDVR_val_le_one_iff]
    have := (WeierstrassCurve.valuation_Δ_aux (ratPlaceDVR v) (W.minimal (ratPlaceDVR v))).2
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at this
  have hM : (W.minimal (ratPlaceDVR v)).IsMinimal (ratPlaceDVR v) := inferInstance
  have hvalD :
      (IsDiscreteValuationRing.maximalIdeal (ratPlaceDVR v)).valuation ℚ
        (W.minimal (ratPlaceDVR v)).Δ = 1 :=
    (ratPlaceDVR_val_eq_one_iff v (minimal_Δ_ne_zero_rat v W)).mpr (le_antisymm hle1 hge1)
  exact hbad ((WeierstrassCurve.hasGoodReduction_iff (ratPlaceDVR v) _).mpr ⟨hM, hvalD⟩)

private lemma ellipticBadPlacesRat_smul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange ℚ) :
    ellipticBadPlacesRat (C • W) = ellipticBadPlacesRat W := by
  ext v
  simp only [mem_ellipticBadPlacesRat_iff, hasGoodReduction_minimal_smul_rat_iff]

/-- Squarefree conductor radical `rad(N_W) = ∏_{v ∈ ellipticBadPlacesRat W} N(v) ∈ ℕ` of an elliptic
curve `W / ℚ`. Since every bad prime `p` divides the arithmetic conductor `N_W` to exponent `f_p ≥ 1`,
`1 ≤ ellipticConductorRadical W` and `ellipticConductorRadical W ∣ N_W`. -/
def ellipticConductorRadical (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ :=
  ∏ v ∈ ellipticBadPlacesRat W, Ideal.absNorm v.maximalIdeal.asIdeal

lemma ellipticConductorRadical_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    1 ≤ ellipticConductorRadical W := by
  unfold ellipticConductorRadical
  exact Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun v _ =>
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'

lemma ellipticConductorRadical_smul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange ℚ) :
    ellipticConductorRadical (C • W) = ellipticConductorRadical W := by
  simp only [ellipticConductorRadical, ellipticBadPlacesRat_smul]

private lemma exists_scalingMinimal_factor (A₀ B₀ : ℤ) (hΔ : negCubicDiscr A₀ B₀ ≠ 0) :
    ∃ A B k : ℤ, k ≠ 0 ∧ negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      A₀ = k ^ 4 * A ∧ B₀ = k ^ 6 * B := by
  suffices ∀ (n : ℕ) (A₀ B₀ : ℤ), (negCubicDiscr A₀ B₀).natAbs = n → negCubicDiscr A₀ B₀ ≠ 0 →
      ∃ A B k : ℤ, k ≠ 0 ∧ negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
        A₀ = k ^ 4 * A ∧ B₀ = k ^ 6 * B from this _ A₀ B₀ rfl hΔ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A₀ B₀ hn hΔ₀
    by_cases hmin : IsScalingMinimal A₀ B₀
    · exact ⟨A₀, B₀, 1, one_ne_zero, hΔ₀, hmin, by ring, by ring⟩
    · simp only [IsScalingMinimal, not_not] at hmin
      obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hmin
      have hΔ_eq : negCubicDiscr A₀ B₀ = (p : ℤ) ^ 12 * negCubicDiscr A₁ B₁ := by
        simp only [negCubicDiscr, hA₁, hB₁]
        ring
      have hΔ₁ : negCubicDiscr A₁ B₁ ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, mul_zero])
      have hp2 : 2 ≤ p := hp.two_le
      have hp12 : 1 < p ^ 12 := one_lt_pow₀ (by omega : 1 < p) (by decide)
      have hlt : (negCubicDiscr A₁ B₁).natAbs < n := by
        rw [← hn, hΔ_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos₁ : 0 < (negCubicDiscr A₁ B₁).natAbs := Int.natAbs_pos.mpr hΔ₁
        nlinarith
      obtain ⟨A, B, k₁, hk₁, hΔ, hminAB, hA, hB⟩ := ih _ hlt A₁ B₁ rfl hΔ₁
      refine ⟨A, B, (p : ℤ) * k₁, mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hk₁,
        hΔ, hminAB, ?_, ?_⟩
      · rw [hA₁, hA]; ring
      · rw [hB₁, hB]; ring

/-- Every elliptic curve `W : WeierstrassCurve ℚ` is isomorphic via an explicit `VariableChange ℚ`
to a scaling-minimal integral short Weierstrass curve `shortWeierstrass A B`. -/
lemma exists_scalingMinimal_shortWeierstrass (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧ C • W = shortWeierstrass A B := by
  letI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  let W₁ := W.toShortNF • W
  have hW₁_short : W₁.IsShortNF := W.toShortNF_spec
  let D : ℕ := W₁.a₄.den * W₁.a₆.den
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD_inv_ne : ((D : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')
  let C_int : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 ((D : ℚ)⁻¹) hD_inv_ne, 0, 0, 0⟩
  let A₀ : ℤ := (D : ℤ) ^ 3 * (W₁.a₆.den : ℤ) * W₁.a₄.num
  let B₀ : ℤ := (D : ℤ) ^ 5 * (W₁.a₄.den : ℤ) * W₁.a₆.num
  have hC_int : C_int • W₁ = shortWeierstrass A₀ B₀ := by
    ext
    · simp [C_int, WeierstrassCurve.variableChange_a₁, shortWeierstrass]
    · simp [C_int, WeierstrassCurve.variableChange_a₂, shortWeierstrass]
    · simp [C_int, WeierstrassCurve.variableChange_a₃, shortWeierstrass]
    · simp only [C_int, WeierstrassCurve.variableChange_a₄, hW₁_short.a₁, hW₁_short.a₂,
        hW₁_short.a₃, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      dsimp only [A₀, D]
      push_cast
      calc ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 4 * W₁.a₄
          = ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 3 * (W₁.a₆.den : ℚ) *
              (W₁.a₄ * (W₁.a₄.den : ℚ)) := by ring
        _ = ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 3 * (W₁.a₆.den : ℚ) * (W₁.a₄.num : ℚ) := by
              rw [Rat.mul_den_eq_num]
    · simp only [C_int, WeierstrassCurve.variableChange_a₆, hW₁_short.a₁, hW₁_short.a₂,
        hW₁_short.a₃, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        mul_zero, sub_zero, add_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0)]
      dsimp only [B₀, D]
      push_cast
      calc ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 6 * W₁.a₆
          = ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 5 * (W₁.a₄.den : ℚ) *
              (W₁.a₆ * (W₁.a₆.den : ℚ)) := by ring
        _ = ((W₁.a₄.den : ℚ) * (W₁.a₆.den : ℚ)) ^ 5 * (W₁.a₄.den : ℚ) * (W₁.a₆.num : ℚ) := by
              rw [Rat.mul_den_eq_num]
  haveI hW₀_ell : (shortWeierstrass A₀ B₀).IsElliptic := by
    rw [← hC_int]; infer_instance
  have hΔ₀ : negCubicDiscr A₀ B₀ ≠ 0 := by
    intro h0
    have hΔ_zero : (shortWeierstrass A₀ B₀).Δ = 0 := by
      rw [shortWeierstrass_Δ, h0, mul_zero, Int.cast_zero]
    exact (shortWeierstrass A₀ B₀).isUnit_Δ.ne_zero hΔ_zero
  obtain ⟨A, B, k, hk, hΔ, hmin, hA₀, hB₀⟩ := exists_scalingMinimal_factor A₀ B₀ hΔ₀
  let C_min : WeierstrassCurve.VariableChange ℚ :=
    ⟨Units.mk0 (k : ℚ) (Int.cast_ne_zero.mpr hk), 0, 0, 0⟩
  have hC_min : C_min • shortWeierstrass A₀ B₀ = shortWeierstrass A B := by
    have hk_ne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    ext
    · simp [C_min, WeierstrassCurve.variableChange_a₁, shortWeierstrass]
    · simp [C_min, WeierstrassCurve.variableChange_a₂, shortWeierstrass]
    · simp [C_min, WeierstrassCurve.variableChange_a₃, shortWeierstrass]
    · simp only [C_min, WeierstrassCurve.variableChange_a₄, shortWeierstrass, hA₀,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0)]
      push_cast; field_simp
    · simp only [C_min, WeierstrassCurve.variableChange_a₆, shortWeierstrass, hB₀,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
      push_cast; field_simp
  refine ⟨A, B, C_min * (C_int * W.toShortNF), hΔ, hmin, ?_⟩
  rw [mul_smul, mul_smul, hC_int, hC_min]

private lemma rat_natAbs_eq_prod_sUnitSupport {z : ℤ} (hz : z ≠ 0) :
    ∏ u ∈ sUnitSupport (z : ℚ) (Int.cast_ne_zero.mpr hz),
      (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (z : ℚ)).toNat = z.natAbs := by
  have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  let S := sUnitSupport (z : ℚ) hq
  have hpf := NumberField.prod_abs_eq_one hq
  have hsupp : (fun u : FinitePlace ℚ => u (z : ℚ)).mulSupport ⊆ (S : Set (FinitePlace ℚ)) :=
    fun u hu => (mem_sUnitSupport_iff hq u).mpr hu
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
  have hinf : ∏ w : InfinitePlace ℚ, w (z : ℚ) ^ w.mult = (z.natAbs : ℝ) := by
    have hval : ∀ w : InfinitePlace ℚ, w (z : ℚ) = (z.natAbs : ℝ) := fun w => by
      obtain ⟨φ, hφ⟩ := w.2
      have h1 : ‖φ (z : ℚ)‖ = w (z : ℚ) := DFunLike.congr_fun hφ (z : ℚ)
      rw [← h1, eq_ratCast φ, Rat.cast_intCast, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs z, Int.cast_natCast]
    calc ∏ w : InfinitePlace ℚ, w (z : ℚ) ^ w.mult
        = ∏ w : InfinitePlace ℚ, (z.natAbs : ℝ) ^ w.mult := by
            refine Finset.prod_congr rfl fun w _ => by rw [hval w]
      _ = (z.natAbs : ℝ) ^ (∑ w : InfinitePlace ℚ, w.mult) :=
            Finset.prod_pow_eq_pow_sum Finset.univ _ (z.natAbs : ℝ)
      _ = (z.natAbs : ℝ) := by rw [InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]
  rw [hinf] at hpf
  let P_nat : ℕ := ∏ u ∈ S,
    (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (z : ℚ)).toNat
  have hfin : ∏ u ∈ S, u (z : ℚ) = (P_nat : ℝ)⁻¹ := by
    dsimp only [P_nat]
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [finitePlace_eq_absNorm_zpow_neg_ordPlace u hq]
    have hnn : 0 ≤ ordPlace u (z : ℚ) := ordPlace_intCast_nonneg u hz
    have htoNat : ordPlace u (z : ℚ) = ((ordPlace u (z : ℚ)).toNat : ℤ) :=
      (Int.toNat_of_nonneg hnn).symm
    conv_lhs => rw [htoNat]
    rw [zpow_neg, zpow_natCast, Nat.cast_pow]
  rw [hfin] at hpf
  have hP_pos : 0 < P_nat := by
    dsimp only [P_nat]
    refine Finset.prod_pos fun u _ => pow_pos ?_ _
    exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal)
  have hP_posR : (0 : ℝ) < (P_nat : ℝ) := by exact_mod_cast hP_pos
  have hreal : (z.natAbs : ℝ) = (P_nat : ℝ) := (mul_inv_eq_one₀ hP_posR.ne').mp hpf
  exact_mod_cast hreal.symm

private lemma int_pow_dvd_of_ordPlace_ge (v : FinitePlace ℚ) {p : ℕ}
    (hN : Ideal.absNorm v.maximalIdeal.asIdeal = p) {z : ℤ} {k : ℕ}
    (hz : z ≠ 0) (hk : (k : ℤ) ≤ ordPlace v (z : ℚ)) :
    (p : ℤ) ^ k ∣ z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hv_mem : v ∈ sUnitSupport (z : ℚ) hq := by
    by_contra hnot
    have h0 := ordPlace_eq_zero_of_notMem_sUnitSupport hq hnot
    omega
  have hprod := rat_natAbs_eq_prod_sUnitSupport hz
  have hdvd1 : p ^ (ordPlace v (z : ℚ)).toNat ∣ z.natAbs := by
    rw [← hN, ← hprod]
    exact Finset.dvd_prod_of_mem
      (fun u : FinitePlace ℚ => (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (z : ℚ)).toNat)
      hv_mem
  have hle_k : k ≤ (ordPlace v (z : ℚ)).toNat := by omega
  have hdvd2 : p ^ k ∣ z.natAbs := (Nat.pow_dvd_pow p hle_k).trans hdvd1
  exact Int.ofNat_dvd_left.mpr (by simpa using hdvd2)

private lemma exists_ratFinitePlace_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : FinitePlace ℚ,
      Ideal.absNorm v.maximalIdeal.asIdeal = p ∧ ordPlace v (p : ℚ) = 1 := by
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : ∏ u ∈ sUnitSupport (p : ℚ) hpq,
      (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (p : ℚ)).toNat = p := by
    simpa using rat_natAbs_eq_prod_sUnitSupport hpz
  have hne_emp : (sUnitSupport (p : ℚ) hpq).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.prod_empty] at hprod
    have := hp.two_le
    omega
  obtain ⟨v, hv⟩ := hne_emp
  have hord_ne : ordPlace v (p : ℚ) ≠ 0 := by
    intro h0
    have hv1 : v (p : ℚ) = 1 := by
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hpq, h0, neg_zero, zpow_zero]
    exact ((mem_sUnitSupport_iff hpq v).mp hv) hv1
  have hord_nn : 0 ≤ ordPlace v (p : ℚ) := by
    simpa using ordPlace_intCast_nonneg v hpz
  have he_pos : 1 ≤ (ordPlace v (p : ℚ)).toNat := by omega
  have hN_gt1 : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hdvd : (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (ordPlace v (p : ℚ)).toNat ∣ p := by
    conv_rhs => rw [← hprod]
    exact Finset.dvd_prod_of_mem
      (fun u : FinitePlace ℚ => (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (p : ℚ)).toNat)
      hv
  have hN_dvd : Ideal.absNorm v.maximalIdeal.asIdeal ∣ p :=
    (dvd_pow_self _ (by omega)).trans hdvd
  have hN_eq : Ideal.absNorm v.maximalIdeal.asIdeal = p :=
    (hp.eq_one_or_self_of_dvd _ hN_dvd).resolve_left (by omega)
  rw [hN_eq] at hdvd
  have he_le1 : (ordPlace v (p : ℚ)).toNat ≤ 1 := by
    by_contra hgt
    have h2 : p ^ 2 ∣ p := (Nat.pow_dvd_pow p (by omega : 2 ≤ _)).trans hdvd
    have hle := Nat.le_of_dvd hp.pos h2
    have hp2 := hp.two_le
    nlinarith
  have he_eq1 : (ordPlace v (p : ℚ)).toNat = 1 := by omega
  exact ⟨v, hN_eq, by omega⟩

private lemma prime_dvd_six_mul_conductorRadical_of_scalingMinimal
    {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (hmin : IsScalingMinimal A B)
    {p : ℕ} (hp : p.Prime) (hp_cond : p = 2 ∨ p = 3 ∨ (p : ℤ) ∣ negCubicDiscr A B) :
    letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
    p ∣ 6 * ellipticConductorRadical (shortWeierstrass A B) := by
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  by_cases hp5 : p < 5
  · have hp2 := hp.two_le
    have hp23 : p = 2 ∨ p = 3 := by
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact absurd hp (by decide)
    rcases hp23 with rfl | rfl
    · exact dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _
    · exact dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _
  · push Not at hp5
    have hp_dvd : (p : ℤ) ∣ negCubicDiscr A B := by
      rcases hp_cond with rfl | rfl | h
      · omega
      · omega
      · exact h
    obtain ⟨v, hN, hord_p⟩ := exists_ratFinitePlace_of_prime hp
    suffices hbad : v ∈ ellipticBadPlacesRat (shortWeierstrass A B) by
      refine dvd_mul_of_dvd_right ?_ 6
      rw [← hN]
      exact Finset.dvd_prod_of_mem
        (fun u : FinitePlace ℚ => Ideal.absNorm u.maximalIdeal.asIdeal) hbad
    rw [mem_ellipticBadPlacesRat_iff]
    intro hgood
    let R := ratPlaceDVR v
    let W₀ := shortWeierstrass A B
    let C := (W₀.exists_isMinimal R).choose
    let W_v := W₀.minimal R
    have hWv_eq : W_v = C • W₀ := rfl
    have hI : W_v.IsIntegral R := inferInstance
    have hval1 : (IsDiscreteValuationRing.maximalIdeal R).valuation ℚ W_v.Δ = 1 :=
      hgood.goodReduction
    have hWv_Δ_ne : W_v.Δ ≠ 0 := by
      rw [hWv_eq]; exact (C • W₀).isUnit_Δ.ne_zero
    have hv_Δ1 : v W_v.Δ = 1 := (ratPlaceDVR_val_eq_one_iff v hWv_Δ_ne).mp hval1
    have hord_Wv_Δ : ordPlace v W_v.Δ = 0 := by
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hWv_Δ_ne] at hv_Δ1
      have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      exact neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hv_Δ1)
    have hord_const_zero : ∀ c : ℤ, c ≠ 0 → ¬ (p ∣ c.natAbs) → ordPlace v (c : ℚ) = 0 := by
      intro c hc hnot_dvd
      have hnn := ordPlace_intCast_nonneg v hc
      by_contra hne0
      have hge1 : (1 : ℤ) ≤ ordPlace v (c : ℚ) := by omega
      have hdvd := int_pow_dvd_of_ordPlace_ge v hN hc hge1
      rw [pow_one] at hdvd
      exact hnot_dvd (Int.natCast_dvd.mp hdvd)
    have hp_not_dvd_pow23 : ∀ a b : ℕ, ¬ (p ∣ 2 ^ a * 3 ^ b) := by
      intro a b hd
      rcases hp.dvd_mul.mp hd with h2 | h3
      · have := hp.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by decide) this; omega
      · have := hp.dvd_of_dvd_pow h3
        have := Nat.le_of_dvd (by decide) this; omega
    have hord_16 : ordPlace v ((-16 : ℤ) : ℚ) = 0 :=
      hord_const_zero (-16) (by decide) (by simpa using hp_not_dvd_pow23 4 0)
    have hord_48 : ordPlace v ((-48 : ℤ) : ℚ) = 0 :=
      hord_const_zero (-48) (by decide) (by simpa using hp_not_dvd_pow23 4 1)
    have hord_864 : ordPlace v ((-864 : ℤ) : ℚ) = 0 :=
      hord_const_zero (-864) (by decide) (by simpa using hp_not_dvd_pow23 5 3)
    have hord_Δ' : 1 ≤ ordPlace v (negCubicDiscr A B : ℚ) := by
      obtain ⟨m, hm⟩ := hp_dvd
      have hm0 : m ≠ 0 := fun h0 => hΔ (by rw [hm, h0, mul_zero])
      have hcast : (negCubicDiscr A B : ℚ) = (p : ℚ) * (m : ℚ) := by
        rw [hm]; push_cast; rfl
      rw [hcast, ordPlace_mul v (Nat.cast_ne_zero.mpr hp.ne_zero) (Int.cast_ne_zero.mpr hm0),
        hord_p]
      have := ordPlace_intCast_nonneg v hm0
      omega
    have hu_ne : (C.u : ℚ) ≠ 0 := Units.ne_zero C.u
    have hu_inv_ne : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero C.u⁻¹
    have hord_u_inv : ordPlace v ((C.u⁻¹ : ℚˣ) : ℚ) = -ordPlace v (C.u : ℚ) := by
      have h1 : ((C.u⁻¹ : ℚˣ) : ℚ) * (C.u : ℚ) = 1 := Units.inv_mul C.u
      have hmul := ordPlace_mul v hu_inv_ne hu_ne
      rw [h1, ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero
        (by simp [mem_sUnitSupport_iff])] at hmul
      omega
    have hord_W0_Δ : ordPlace v W₀.Δ = ordPlace v (negCubicDiscr A B : ℚ) := by
      have hcast : W₀.Δ = ((-16 : ℤ) : ℚ) * (negCubicDiscr A B : ℚ) := by
        rw [shortWeierstrass_Δ]; push_cast; rfl
      rw [hcast, ordPlace_mul v (by norm_num) (Int.cast_ne_zero.mpr hΔ), hord_16, zero_add]
    have hord_u_pos : 1 ≤ ordPlace v (C.u : ℚ) := by
      have hΔ_rel : W_v.Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * W₀.Δ := by
        rw [hWv_eq, WeierstrassCurve.variableChange_Δ]
      rw [hΔ_rel, ordPlace_mul v (pow_ne_zero 12 hu_inv_ne) W₀.isUnit_Δ.ne_zero,
        ordPlace_pow v hu_inv_ne 12, hord_u_inv, hord_W0_Δ] at hord_Wv_Δ
      omega
    have hA_dvd : (p : ℤ) ^ 4 ∣ A := by
      by_cases hA0 : A = 0
      · simp [hA0]
      · have hc4_int : v W_v.c₄ ≤ 1 :=
          (ratPlaceDVR_lift_iff v W_v.c₄).mp ⟨_, W_v.integralModel_c₄_eq R⟩
        have hc4_rel : W_v.c₄ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * ((-48 : ℤ) : ℚ) * (A : ℚ) := by
          rw [hWv_eq, WeierstrassCurve.variableChange_c₄, shortWeierstrass_c₄]
          push_cast; ring
        have hc4_ne : W_v.c₄ ≠ 0 := by
          rw [hc4_rel]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu_inv_ne) (by norm_num))
            (Int.cast_ne_zero.mpr hA0)
        have hnn := (finitePlace_le_one_iff_ordPlace_nonneg v hc4_ne).mp hc4_int
        rw [hc4_rel,
          ordPlace_mul v (mul_ne_zero (pow_ne_zero 4 hu_inv_ne) (by norm_num))
            (Int.cast_ne_zero.mpr hA0),
          ordPlace_mul v (pow_ne_zero 4 hu_inv_ne) (by norm_num),
          ordPlace_pow v hu_inv_ne 4, hord_u_inv, hord_48, add_zero] at hnn
        exact int_pow_dvd_of_ordPlace_ge v hN hA0 (by omega)
    have hB_dvd : (p : ℤ) ^ 6 ∣ B := by
      by_cases hB0 : B = 0
      · simp [hB0]
      · have hc6_int : v W_v.c₆ ≤ 1 :=
          (ratPlaceDVR_lift_iff v W_v.c₆).mp ⟨_, W_v.integralModel_c₆_eq R⟩
        have hc6_rel : W_v.c₆ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * ((-864 : ℤ) : ℚ) * (B : ℚ) := by
          rw [hWv_eq, WeierstrassCurve.variableChange_c₆, shortWeierstrass_c₆]
          push_cast; ring
        have hc6_ne : W_v.c₆ ≠ 0 := by
          rw [hc6_rel]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hu_inv_ne) (by norm_num))
            (Int.cast_ne_zero.mpr hB0)
        have hnn := (finitePlace_le_one_iff_ordPlace_nonneg v hc6_ne).mp hc6_int
        rw [hc6_rel,
          ordPlace_mul v (mul_ne_zero (pow_ne_zero 6 hu_inv_ne) (by norm_num))
            (Int.cast_ne_zero.mpr hB0),
          ordPlace_mul v (pow_ne_zero 6 hu_inv_ne) (by norm_num),
          ordPlace_pow v hu_inv_ne 6, hord_u_inv, hord_864, add_zero] at hnn
        exact int_pow_dvd_of_ordPlace_ge v hN hB0 (by omega)
    exact hmin ⟨p, hp, hA_dvd, hB_dvd⟩

/-! ## Section 2: Classical `(x - e_i)` `2`-Descent into Unramified Subfields of `ℂ` -/

private lemma cubic_degree_and_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 3 + C a * X + C b : R[X]).degree = 3 ∧
    (X ^ 3 + C a * X + C b : R[X]).Monic ∧
    (X ^ 3 + C a * X + C b : R[X]).natDegree = 3 := by
  have hdeg1 : (X ^ 3 + C a * X : R[X]).degree = 3 := by
    rw [degree_add_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by norm_num)
  have hdeg : (X ^ 3 + C a * X + C b : R[X]).degree = 3 := by
    rw [degree_add_eq_left_of_degree_lt]
    · exact hdeg1
    · rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hmon1 : (X ^ 3 + C a * X : R[X]).Monic :=
    (monic_X_pow 3).add_of_left (lt_of_le_of_lt (degree_C_mul_X_le a) (by norm_num))
  have hmon : (X ^ 3 + C a * X + C b : R[X]).Monic :=
    hmon1.add_of_left (by rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by norm_num))
  have hnat : (X ^ 3 + C a * X + C b : R[X]).natDegree = 3 := by
    have h := Polynomial.degree_eq_natDegree hmon.ne_zero
    rw [hdeg] at h
    exact WithBot.coe_inj.mp h.symm
  exact ⟨hdeg, hmon, hnat⟩

private lemma exists_three_cubic_roots (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0) :
    ∃ e : Fin 3 → ℂ,
      (∀ z : ℂ, z ^ 3 + (A : ℂ) * z + (B : ℂ) = (z - e 0) * (z - e 1) * (z - e 2)) ∧
      (∀ i : Fin 3, (e i) ^ 3 + (A : ℂ) * (e i) + (B : ℂ) = 0) ∧
      Pairwise (fun i j : Fin 3 => e i ≠ e j) ∧
      (∀ i : Fin 3, 3 * (e i) ^ 2 + (A : ℂ) ≠ 0) ∧
      (∀ i : Fin 3,
        (3 * (e i) ^ 2 + (A : ℂ)) *
          (6 * (A : ℂ) * (e i) ^ 2 - 9 * (B : ℂ) * (e i) + 4 * (A : ℂ) ^ 2) =
            (negCubicDiscr A B : ℂ)) := by
  let f : ℂ[X] := X ^ 3 + C (A : ℂ) * X + C (B : ℂ)
  have hf_deg : f.degree = 3 := (cubic_degree_and_monic ℂ (A : ℂ) (B : ℂ)).1
  obtain ⟨e₀, he₀_root⟩ := Complex.exists_root (f := f) (by rw [hf_deg]; norm_num)
  have he₀ : e₀ ^ 3 + (A : ℂ) * e₀ + (B : ℂ) = 0 := by
    simpa [f, IsRoot.def] using he₀_root
  let q : ℂ[X] := X ^ 2 + C e₀ * X + C (e₀ ^ 2 + (A : ℂ))
  have hq_deg : q.degree = 2 := by
    dsimp only [q]
    have h1 : (X ^ 2 + C e₀ * X : ℂ[X]).degree = 2 := by
      rw [degree_add_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt (degree_C_mul_X_le e₀) (by norm_num)
    rw [degree_add_eq_left_of_degree_lt]
    · exact h1
    · rw [h1]; exact lt_of_le_of_lt degree_C_le (by norm_num)
  obtain ⟨e₁, he₁_root⟩ := Complex.exists_root (f := q) (by rw [hq_deg]; norm_num)
  have he₁ : e₁ ^ 2 + e₀ * e₁ + (e₀ ^ 2 + (A : ℂ)) = 0 := by
    simpa [q, IsRoot.def] using he₁_root
  let e₂ : ℂ := -e₀ - e₁
  let e : Fin 3 → ℂ := ![e₀, e₁, e₂]
  have he0 : e 0 = e₀ := rfl
  have he1 : e 1 = e₁ := rfl
  have he2 : e 2 = -e₀ - e₁ := rfl
  have hfac : ∀ z : ℂ, z ^ 3 + (A : ℂ) * z + (B : ℂ) = (z - e 0) * (z - e 1) * (z - e 2) := by
    intro z
    rw [he0, he1, he2]
    linear_combination he₀ + (z - e₀) * he₁
  have hroots : ∀ i : Fin 3, (e i) ^ 3 + (A : ℂ) * (e i) + (B : ℂ) = 0 := by
    intro i
    rw [hfac (e i)]
    fin_cases i <;> simp
  have hdisc : ((e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0)) ^ 2 = -(negCubicDiscr A B : ℂ) := by
    rw [he0, he1, he2]
    dsimp only [negCubicDiscr]
    push_cast
    have hA_eq : (A : ℂ) = -e₀ ^ 2 - e₀ * e₁ - e₁ ^ 2 := by linear_combination he₁
    have hB_eq : (B : ℂ) = e₀ * e₁ * (e₀ + e₁) := by linear_combination he₀ - e₀ * he₁
    rw [hA_eq, hB_eq]
    ring
  have hΔ_C : (negCubicDiscr A B : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  have hprod_ne : (e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0) ≠ 0 := by
    intro h0
    apply neg_ne_zero.mpr hΔ_C
    rw [← hdisc, h0, zero_pow two_ne_zero]
  have h01 : e 0 ≠ e 1 := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
  have h12 : e 1 ≠ e 2 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
  have h20 : e 2 ≠ e 0 := sub_ne_zero.mp (right_ne_zero_of_mul hprod_ne)
  have hpw : Pairwise (fun i j : Fin 3 => e i ≠ e j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h20.symm
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h20
    · exact h12.symm
    · exact absurd rfl hij
  have hcofac : ∀ i : Fin 3,
      (3 * (e i) ^ 2 + (A : ℂ)) *
        (6 * (A : ℂ) * (e i) ^ 2 - 9 * (B : ℂ) * (e i) + 4 * (A : ℂ) ^ 2) =
          (negCubicDiscr A B : ℂ) := by
    intro i
    dsimp only [negCubicDiscr]
    push_cast
    linear_combination (18 * (A : ℂ) * (e i) - 27 * (B : ℂ)) * hroots i
  have hderiv_ne : ∀ i : Fin 3, 3 * (e i) ^ 2 + (A : ℂ) ≠ 0 := by
    intro i h0
    apply hΔ_C
    rw [← hcofac i, h0, zero_mul]
  exact ⟨e, hfac, hroots, hpw, hderiv_ne, hcofac⟩

private lemma dvd_of_int_mem_differentIdeal
    (L : Type*) [Field L] [NumberField L] {m : ℤ} (_hm : m ≠ 0)
    (hmem : (m : 𝓞 L) ∈ differentIdeal ℤ (𝓞 L))
    {p : ℕ} (hp : p.Prime) (hp_dvd : (p : ℤ) ∣ NumberField.discr L) :
    (p : ℤ) ∣ m := by
  have hnat_mem : ((m.natAbs : ℕ) : 𝓞 L) ∈ differentIdeal ℤ (𝓞 L) := by
    rcases m.natAbs_eq with hm' | hm'
    · have : (m : 𝓞 L) = ((m.natAbs : ℕ) : 𝓞 L) := by
        conv_lhs => rw [hm']
        exact Int.cast_natCast m.natAbs
      rwa [← this]
    · have : (m : 𝓞 L) = -((m.natAbs : ℕ) : 𝓞 L) := by
        conv_lhs => rw [hm']
        rw [Int.cast_neg, Int.cast_natCast]
      rw [this, neg_mem_iff] at hmem
      exact hmem
  have hle : Ideal.span {((m.natAbs : ℕ) : 𝓞 L)} ≤ differentIdeal ℤ (𝓞 L) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hnat_mem)
  have hdvd : (differentIdeal ℤ (𝓞 L)).absNorm ∣
      (Ideal.span {((m.natAbs : ℕ) : 𝓞 L)}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [NumberField.absNorm_differentIdeal L (𝓞 L), Ideal.absNorm_span_natCast] at hdvd
  have hp_nat : p ∣ (NumberField.discr L).natAbs := Int.natCast_dvd.mp hp_dvd
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow (hp_nat.trans hdvd))

attribute [local instance] FractionRing.liftAlgebra in
private lemma quadratic_pair_prime_dvd_discr
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Module.Finite K L]
    {m : ℤ} (hm : m ≠ 0) (hm_K : (m : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K))
    (α₁ α₂ μ₁ μ₂ : 𝓞 K) (hcomb : μ₁ * α₁ + μ₂ * α₂ = (m : 𝓞 K))
    (θ₁ θ₂ : 𝓞 L)
    (hsq₁ : (θ₁ : L) ^ 2 = algebraMap K L (α₁ : K))
    (hadj₁ : Algebra.adjoin K {(θ₁ : L)} = ⊤)
    (hsq₂ : (θ₂ : L) ^ 2 = algebraMap K L (α₂ : K))
    (hadj₂ : Algebra.adjoin K {(θ₂ : L)} = ⊤)
    {p : ℕ} (hp : p.Prime) (hp_discr : (p : ℤ) ∣ NumberField.discr L) :
    p = 2 ∨ (p : ℤ) ∣ m := by
  haveI : IsIntegralClosure (𝓞 L) (𝓞 K) L :=
    { algebraMap_injective := FaithfulSMul.algebraMap_injective (𝓞 L) L
      isIntegral_iff := fun {y} =>
        ⟨fun hy => ⟨⟨y, isIntegral_trans _ hy⟩, rfl⟩,
         fun ⟨w, hw⟩ => hw ▸ (w.2).tower_top⟩ }
  have hdiff_tower : differentIdeal ℤ (𝓞 L) =
      differentIdeal (𝓞 K) (𝓞 L) * (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) :=
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 L)
  have hsingle : ∀ (α : 𝓞 K) (θ : 𝓞 L),
      (θ : L) ^ 2 = algebraMap K L (α : K) →
      Algebra.adjoin K {(θ : L)} = ⊤ →
      algebraMap (𝓞 K) (𝓞 L) (2 * α) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    intro α θ hθ_sq hadj
    have hθ_int : IsIntegral (𝓞 K) (θ : L) := (θ.2).tower_top
    have hroot : aeval (θ : L) (X * X - C α : (𝓞 K)[X]) = 0 := by
      rw [aeval_def, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C]
      have hmap : algebraMap (𝓞 K) L α = algebraMap K L (α : K) :=
        IsScalarTower.algebraMap_apply (𝓞 K) K L α
      rw [hmap, ← sq, hθ_sq, sub_self]
    obtain ⟨q, hq⟩ : minpoly (𝓞 K) (θ : L) ∣ (X * X - C α : (𝓞 K)[X]) :=
      minpoly.isIntegrallyClosed_dvd hθ_int hroot
    have hmin_eq : minpoly (𝓞 K) (θ : L) = minpoly (𝓞 K) θ :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L)
        (FaithfulSMul.algebraMap_injective (𝓞 L) L) θ
    rw [hmin_eq] at hq
    have hder := congrArg (fun P : (𝓞 K)[X] => aeval θ (derivative P)) hq
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, sub_zero,
      map_add, map_mul, map_one, aeval_X, minpoly.aeval, zero_mul, add_zero] at hder
    have h2θ : (2 : 𝓞 L) * θ ∈ differentIdeal (𝓞 K) (𝓞 L) := by
      have hmem := aeval_derivative_mem_differentIdeal (𝓞 K) K L θ hadj
      have h2 : (1 : 𝓞 L) * θ + θ * 1 = (2 : 𝓞 L) * θ := by ring
      rw [h2] at hder
      rw [hder]
      exact Ideal.mul_mem_right _ _ hmem
    have h2α : algebraMap (𝓞 K) (𝓞 L) (2 * α) = θ * ((2 : 𝓞 L) * θ) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L]
      change algebraMap K L (2 * (α : K)) = algebraMap (𝓞 L) L (θ * ((2 : 𝓞 L) * θ))
      rw [map_mul, map_mul, map_mul, map_ofNat, map_ofNat]
      change (2 : L) * algebraMap K L (α : K) = (θ : L) * ((2 : L) * (θ : L))
      rw [← hθ_sq]
      ring
    rw [h2α]
    exact Ideal.mul_mem_left _ θ h2θ
  have hmem₁ := hsingle α₁ θ₁ hsq₁ hadj₁
  have hmem₂ := hsingle α₂ θ₂ hsq₂ hadj₂
  have h2m_rel : algebraMap (𝓞 K) (𝓞 L) (2 * (m : 𝓞 K)) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    have hlin : algebraMap (𝓞 K) (𝓞 L) (2 * (m : 𝓞 K)) =
        algebraMap (𝓞 K) (𝓞 L) μ₁ * algebraMap (𝓞 K) (𝓞 L) (2 * α₁) +
          algebraMap (𝓞 K) (𝓞 L) μ₂ * algebraMap (𝓞 K) (𝓞 L) (2 * α₂) := by
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1
      rw [← hcomb]; ring
    rw [hlin]
    exact Ideal.add_mem (differentIdeal (𝓞 K) (𝓞 L))
      (Ideal.mul_mem_left (differentIdeal (𝓞 K) (𝓞 L)) _ hmem₁)
      (Ideal.mul_mem_left (differentIdeal (𝓞 K) (𝓞 L)) _ hmem₂)
  have hm_base : algebraMap (𝓞 K) (𝓞 L) (m : 𝓞 K) ∈
      (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) :=
    Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hm_K
  have h2m2_Z : ((2 * m ^ 2 : ℤ) : 𝓞 L) ∈ differentIdeal ℤ (𝓞 L) := by
    have hprod := Ideal.mul_mem_mul h2m_rel hm_base
    rw [← hdiff_tower, ← map_mul] at hprod
    have hcast : algebraMap (𝓞 K) (𝓞 L) ((2 * (m : 𝓞 K)) * (m : 𝓞 K)) =
        ((2 * m ^ 2 : ℤ) : 𝓞 L) := by
      have hint : ((2 * (m : 𝓞 K)) * (m : 𝓞 K) : 𝓞 K) = ((2 * m ^ 2 : ℤ) : 𝓞 K) := by
        push_cast; ring
      rw [hint, map_intCast]
    rwa [hcast] at hprod
  have hm2_ne : (2 * m ^ 2 : ℤ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hm)
  have hdvd_m : (p : ℤ) ∣ 2 * m ^ 2 :=
    dvd_of_int_mem_differentIdeal L hm2_ne h2m2_Z hp hp_discr
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hdvd_m with hp2 | hpm2
  · left
    have hle : p ≤ 2 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd two_pos hp2)
    have := hp.two_le
    omega
  · exact Or.inr (hp_int.dvd_of_dvd_pow hpm2)

private lemma cubicRootField_fd_and_finrank {A B : ℤ} {e : ℂ}
    (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0) :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e} : Set ℂ)
    ∃ (_ : FiniteDimensional ℚ K),
      Module.finrank ℚ K ≤ 3 ∧
      IsIntegral ℤ (⟨e, IntermediateField.mem_adjoin_simple_self ℚ e⟩ : K) := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e} : Set ℂ)
  let e_K : K := ⟨e, IntermediateField.mem_adjoin_simple_self ℚ e⟩
  let P_Z : ℤ[X] := X ^ 3 + C A * X + C B
  have hPZ_mon : P_Z.Monic := (cubic_degree_and_monic ℤ A B).2.1
  have hPZ_root : aeval e_K P_Z = 0 := by
    apply Subtype.ext
    have h1 : ((aeval e_K P_Z : K) : ℂ) = aeval e P_Z := by
      simpa using (Polynomial.aeval_algHom_apply K.val.toIntAlgHom e_K P_Z).symm
    rw [h1, ZeroMemClass.coe_zero]
    simpa [P_Z, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C, eq_intCast] using he
  have he_intZ : IsIntegral ℤ e_K := ⟨P_Z, hPZ_mon, hPZ_root⟩
  have he_intQ : IsIntegral ℚ e := (he_intZ.map (K.val.toIntAlgHom)).tower_top
  haveI hfd : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional he_intQ
  have hfin : Module.finrank ℚ K ≤ 3 := by
    rw [IntermediateField.adjoin.finrank he_intQ]
    let P_Q : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
    have hPQ_mon : P_Q.Monic := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.1
    have hPQ_deg : P_Q.natDegree = 3 := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.2
    have hdvd : minpoly ℚ e ∣ P_Q :=
      minpoly.dvd ℚ e
        (by simpa [P_Q, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C] using he)
    exact (Polynomial.natDegree_le_of_dvd hdvd hPQ_mon.ne_zero).trans (by rw [hPQ_deg])
  exact ⟨hfd, hfin, he_intZ⟩

private lemma cubicRootField_discr_mem_differentIdeal {A B : ℤ} {e : ℂ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hK : K = IntermediateField.adjoin ℚ ({e} : Set ℂ))
    (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0)
    (hcofac : (3 * e ^ 2 + (A : ℂ)) *
        (6 * (A : ℂ) * e ^ 2 - 9 * (B : ℂ) * e + 4 * (A : ℂ) ^ 2) =
          (negCubicDiscr A B : ℂ)) :
    (negCubicDiscr A B : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  have he_mem : e ∈ K := by rw [hK]; exact IntermediateField.mem_adjoin_simple_self ℚ e
  let e_K : K := ⟨e, he_mem⟩
  let P_Z : ℤ[X] := X ^ 3 + C A * X + C B
  have hPZ_mon : P_Z.Monic := (cubic_degree_and_monic ℤ A B).2.1
  have hPZ_root : aeval e_K P_Z = 0 := by
    apply Subtype.ext
    have h1 : ((aeval e_K P_Z : K) : ℂ) = aeval e P_Z := by
      simpa using (Polynomial.aeval_algHom_apply K.val.toIntAlgHom e_K P_Z).symm
    rw [h1, ZeroMemClass.coe_zero]
    simpa [P_Z, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C, eq_intCast] using he
  have he_intZ : IsIntegral ℤ e_K := ⟨P_Z, hPZ_mon, hPZ_root⟩
  let e_O : 𝓞 K := ⟨e_K, he_intZ⟩
  have hadj_Q : Algebra.adjoin ℚ ({(e_O : K)} : Set K) = ⊤ := by
    have hK_top : IntermediateField.adjoin ℚ ({e_K} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmap : ((IntermediateField.adjoin ℚ ({e_K} : Set K)).map K.val) = K := by
        rw [IntermediateField.adjoin_map]
        simpa [e_K] using hK.symm
      have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ ({e_K} : Set K)).map K.val := by
        rw [hmap]; exact x.2
      rcases hx with ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hy
    have halg_eK : IsAlgebraic ℚ e_K := he_intZ.tower_top.isAlgebraic
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg_eK
    change (Algebra.adjoin ℚ ({e_K} : Set K)) = ⊤
    rw [← hsub, hK_top]
    rfl
  obtain ⟨q, hq⟩ : minpoly ℤ e_K ∣ P_Z := minpoly.isIntegrallyClosed_dvd he_intZ hPZ_root
  have hmin_eq : minpoly ℤ e_K = minpoly ℤ e_O :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) e_O
  rw [hmin_eq] at hq
  have hP_der : derivative P_Z = 3 * X ^ 2 + C A := by
    dsimp only [P_Z]
    ext n
    rcases n with _ | _ | _ | n <;> simp
  have hder := congrArg (fun P : ℤ[X] => aeval e_O (derivative P)) hq
  rw [hP_der, derivative_mul] at hder
  simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, eq_intCast, map_intCast,
    minpoly.aeval, zero_mul, add_zero] at hder
  have h3e : (3 : 𝓞 K) * e_O ^ 2 + (A : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
    have hmem := aeval_derivative_mem_differentIdeal ℤ ℚ K e_O hadj_Q
    rw [hder]
    exact Ideal.mul_mem_right _ _ hmem
  have hΔ_eq : (negCubicDiscr A B : 𝓞 K) =
      ((3 : 𝓞 K) * e_O ^ 2 + (A : 𝓞 K)) *
        ((6 : 𝓞 K) * (A : 𝓞 K) * e_O ^ 2 - (9 : 𝓞 K) * (B : 𝓞 K) * e_O +
          (4 : 𝓞 K) * (A : 𝓞 K) ^ 2) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply Subtype.ext
    change (negCubicDiscr A B : ℂ) = _
    push_cast
    exact hcofac.symm
  rw [hΔ_eq]
  exact Ideal.mul_mem_right _ _ h3e

private lemma rat_weierstrass_reduced_form {A B : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) :
    ∃ (r s : ℤ) (d : ℕ),
      0 < d ∧ IsCoprime r (d : ℤ) ∧
      x = (r : ℚ) / (d : ℚ) ^ 2 ∧ y = (s : ℚ) / (d : ℚ) ^ 3 ∧
      s ^ 2 = r ^ 3 + A * r * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6 := by
  let a : ℤ := x.num
  let b : ℕ := x.den
  have hb_pos : 0 < b := x.pos
  have hcop_ab : Nat.Coprime a.natAbs b := x.reduced
  have hx : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
  let u : ℤ := y.num
  let v : ℕ := y.den
  have hv_pos : 0 < v := y.pos
  have hcop_uv : Nat.Coprime u.natAbs v := y.reduced
  have hy : y = (u : ℚ) / (v : ℚ) := (Rat.num_div_den y).symm
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  let N_rhs : ℤ := a ^ 3 + A * a * (b : ℤ) ^ 2 + B * (b : ℤ) ^ 3
  have hclear_Q : ((u ^ 2 * (b : ℤ) ^ 3 : ℤ) : ℚ) = ((N_rhs * (v : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    dsimp only [N_rhs]
    push_cast
    rw [hx, hy] at heq
    have h1 := congrArg (fun t : ℚ => t * ((b : ℚ) ^ 3 * (v : ℚ) ^ 2)) heq
    field_simp at h1
    linarith
  have hclear : u ^ 2 * (b : ℤ) ^ 3 = N_rhs * (v : ℤ) ^ 2 := Int.cast_injective hclear_Q
  have hcop_abZ : IsCoprime a (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_ab
  have hcop_Nb : IsCoprime N_rhs (b : ℤ) := by
    have ha3 : IsCoprime (a ^ 3) (b : ℤ) := hcop_abZ.pow_left
    have hN_eq : N_rhs = a ^ 3 + (b : ℤ) * (A * a * (b : ℤ) + B * (b : ℤ) ^ 2) := by
      dsimp only [N_rhs]; ring
    rw [hN_eq]
    exact ha3.add_mul_left_left (A * a * (b : ℤ) + B * (b : ℤ) ^ 2)
  have hcop_Nb3 : Nat.Coprime N_rhs.natAbs (b ^ 3) := by
    have := hcop_Nb.pow_right (n := 3)
    simpa using Int.isCoprime_iff_nat_coprime.mp this
  have hcop_uv2 : Nat.Coprime (u ^ 2).natAbs (v ^ 2) := by
    rw [Int.natAbs_pow]
    exact hcop_uv.pow 2 2
  have hnat_eq : (u ^ 2).natAbs * b ^ 3 = N_rhs.natAbs * v ^ 2 := by
    have := congrArg Int.natAbs hclear
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hb3_dvd : b ^ 3 ∣ v ^ 2 := by
    have hd : b ^ 3 ∣ N_rhs.natAbs * v ^ 2 := ⟨(u ^ 2).natAbs, by linarith⟩
    exact hcop_Nb3.symm.dvd_of_dvd_mul_left hd
  have hv2_dvd : v ^ 2 ∣ b ^ 3 := by
    have hd : v ^ 2 ∣ (u ^ 2).natAbs * b ^ 3 := ⟨N_rhs.natAbs, by linarith⟩
    exact hcop_uv2.symm.dvd_of_dvd_mul_left hd
  have hbv_eq : b ^ 3 = v ^ 2 := Nat.dvd_antisymm hb3_dvd hv2_dvd
  have hbv_Z : (b : ℤ) ^ 3 = (v : ℤ) ^ 2 := by exact_mod_cast hbv_eq
  have hu2_eq : u ^ 2 = N_rhs := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (Int.natCast_ne_zero.mpr hb_pos.ne'))
    rw [hclear, hbv_Z]
  let q₀ : ℚ := (v : ℚ) / (b : ℚ)
  have hq₀_sq : q₀ ^ 2 = (b : ℚ) := by
    dsimp only [q₀]
    have hbv_Q : (v : ℚ) ^ 2 = (b : ℚ) ^ 3 := by exact_mod_cast hbv_eq.symm
    rw [div_pow, hbv_Q]
    field_simp
  have hq₀_int : IsIntegral ℤ q₀ := by
    refine ⟨X ^ 2 - C (b : ℤ), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [hq₀_sq]
  obtain ⟨dz, hdz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq₀_int
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; positivity
  have hdz_pos : 0 < dz := by
    have : (0 : ℚ) < (dz : ℚ) := by
      change (0 : ℚ) < algebraMap ℤ ℚ dz
      rwa [hdz]
    exact_mod_cast this
  let d : ℕ := dz.toNat
  have hd_pos : 0 < d := by omega
  have hd_Q : (d : ℚ) = q₀ := by
    have : (dz : ℚ) = q₀ := hdz
    have hd_Z : (d : ℤ) = dz := Int.toNat_of_nonneg hdz_pos.le
    rw [← this, ← hd_Z]
    norm_cast
  have hb_d2 : b = d ^ 2 := by
    have : (b : ℚ) = ((d ^ 2 : ℕ) : ℚ) := by push_cast; rw [hd_Q, hq₀_sq]
    exact_mod_cast this
  have hv_d3 : v = d ^ 3 := by
    have : (v : ℚ) = ((d ^ 3 : ℕ) : ℚ) := by
      push_cast
      have hvb : (v : ℚ) = q₀ * (b : ℚ) := by dsimp only [q₀]; field_simp
      rw [hvb, ← hd_Q, hb_d2]
      push_cast; ring
    exact_mod_cast this
  have hcop_ad : IsCoprime a (d : ℤ) := by
    rw [hb_d2] at hcop_abZ
    push_cast at hcop_abZ
    have hmul : IsCoprime a ((d : ℤ) * (d : ℤ)) := by rwa [sq] at hcop_abZ
    exact hmul.of_mul_right_left
  refine ⟨a, u, d, hd_pos, hcop_ad, ?_, ?_, ?_⟩
  · rw [hx, hb_d2]; push_cast; rfl
  · rw [hy, hv_d3]; push_cast; rfl
  · rw [hu2_eq]; dsimp only [N_rhs]; rw [hb_d2]; push_cast; ring

private lemma adjoin_quadratic_finrank_and_discr
    {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) {e : ℂ}
    (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0)
    (hcofac : (3 * e ^ 2 + (A : ℂ)) *
        (6 * (A : ℂ) * e ^ 2 - 9 * (B : ℂ) * e + 4 * (A : ℂ) ^ 2) =
          (negCubicDiscr A B : ℂ))
    {L : IntermediateField ℚ ℂ} {θ₁ θ₂ : ℂ}
    (hL₁ : L = IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ))
    (hL₂ : L = IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ)) :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e} : Set ℂ)
    ∀ (_ : FiniteDimensional ℚ K),
      (∃ (α₁ α₂ μ₁ μ₂ : 𝓞 K),
        θ₁ ^ 2 = (((α₁ : 𝓞 K) : K) : ℂ) ∧
        θ₂ ^ 2 = (((α₂ : 𝓞 K) : K) : ℂ) ∧
        μ₁ * α₁ + μ₂ * α₂ = (negCubicDiscr A B : 𝓞 K)) →
      ∃ (_ : FiniteDimensional ℚ L),
        Module.finrank ℚ L ≤ 6 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr L _ ⟨⟩ →
          p = 2 ∨ (p : ℤ) ∣ negCubicDiscr A B := by
  intro K hfdK ⟨α₁, α₂, μ₁, μ₂, hsq₁, hsq₂, hcomb⟩
  obtain ⟨_, hfinK, _⟩ := cubicRootField_fd_and_finrank he
  haveI : FiniteDimensional ℚ K := hfdK
  haveI : NumberField K := ⟨⟩
  have hΔ_diffK : (negCubicDiscr A B : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) :=
    cubicRootField_discr_mem_differentIdeal K rfl he hcofac
  have hKL : K ≤ L := by
    rw [hL₁]
    exact IntermediateField.adjoin.mono _ _ _ (by intro x hx; simp at hx; simp [hx])
  letI : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  have hgen : ∀ (ϑ : ℂ) (α : 𝓞 K),
      L = IntermediateField.adjoin ℚ ({e, ϑ} : Set ℂ) →
      ϑ ^ 2 = (((α : 𝓞 K) : K) : ℂ) →
      ∃ (_ : FiniteDimensional ℚ L) (ϑ_O : 𝓞 L),
        Module.finrank ℚ L ≤ 6 ∧
        ((ϑ_O : L) : ℂ) = ϑ ∧
        (ϑ_O : L) ^ 2 = algebraMap K L (α : K) ∧
        Algebra.adjoin K ({(ϑ_O : L)} : Set L) = ⊤ := by
    intro ϑ α hL_ϑ hsq_ϑ
    have hϑ_mem : ϑ ∈ L := by
      rw [hL_ϑ]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
    let ϑ_L : L := ⟨ϑ, hϑ_mem⟩
    have hϑ_sq_L : ϑ_L ^ 2 = algebraMap K L (α : K) := by
      apply Subtype.ext
      change ϑ ^ 2 = ((α : K) : ℂ)
      exact hsq_ϑ
    let Q_K : K[X] := X ^ 2 - C (α : K)
    have hQK_mon : Q_K.Monic := monic_X_pow_sub_C (α : K) two_ne_zero
    have hQK_deg : Q_K.natDegree = 2 := natDegree_X_pow_sub_C
    have hQK_root : aeval ϑ_L Q_K = 0 := by
      simp [Q_K, aeval_sub, aeval_X_pow, aeval_C, hϑ_sq_L]
    have hϑ_intK : IsIntegral K ϑ_L := ⟨Q_K, hQK_mon, hQK_root⟩
    have hF_top : IntermediateField.adjoin K ({ϑ_L} : Set L) = ⊤ := by
      let F := IntermediateField.adjoin K ({ϑ_L} : Set L)
      let F_C : IntermediateField ℚ ℂ := (F.restrictScalars ℚ).map L.val
      have he_FC : e ∈ F_C := by
        let e_K : K := ⟨e, IntermediateField.mem_adjoin_simple_self ℚ e⟩
        refine ⟨algebraMap K L e_K, ?_, rfl⟩
        change algebraMap K L e_K ∈ F
        exact F.algebraMap_mem e_K
      have hϑ_FC : ϑ ∈ F_C := ⟨ϑ_L, IntermediateField.mem_adjoin_simple_self K ϑ_L, rfl⟩
      have hL_le : L ≤ F_C := by
        rw [hL_ϑ, IntermediateField.adjoin_le_iff]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hze | hz2
        · rw [hze]; exact he_FC
        · rw [Set.mem_singleton_iff.mp hz2]; exact hϑ_FC
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨y, hyF, hyz⟩ := hL_le z.2
      have hy_eq : y = z := Subtype.ext hyz
      exact hy_eq ▸ hyF
    haveI hfd_F : FiniteDimensional K ↥(IntermediateField.adjoin K ({ϑ_L} : Set L)) :=
      IntermediateField.adjoin.finiteDimensional hϑ_intK
    have eqvF : ↥(IntermediateField.adjoin K ({ϑ_L} : Set L)) ≃ₐ[K] L :=
      (IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv
    haveI hfd_KL : FiniteDimensional K L := Module.Finite.equiv eqvF.toLinearEquiv
    haveI hfd_QL : FiniteDimensional ℚ L := Module.Finite.trans K L
    have hfin_KL : Module.finrank K L ≤ 2 := by
      rw [← eqvF.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hϑ_intK]
      have hdvd : minpoly K ϑ_L ∣ Q_K := minpoly.dvd K ϑ_L hQK_root
      exact (Polynomial.natDegree_le_of_dvd hdvd hQK_mon.ne_zero).trans (by rw [hQK_deg])
    have hfin_QL : Module.finrank ℚ L ≤ 6 := by
      rw [← Module.finrank_mul_finrank ℚ K L]
      exact Nat.mul_le_mul hfinK hfin_KL
    have hadj_K : Algebra.adjoin K ({ϑ_L} : Set L) = ⊤ := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hϑ_intK.isAlgebraic
      change (Algebra.adjoin K ({ϑ_L} : Set L)) = ⊤
      rw [← hsub, hF_top]
      rfl
    have hϑ_intOK : IsIntegral (𝓞 K) ϑ_L := by
      refine ⟨X ^ 2 - C α, monic_X_pow_sub_C α two_ne_zero, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C,
        IsScalarTower.algebraMap_apply (𝓞 K) K L α, hϑ_sq_L, sub_self]
    have hϑ_intZ : IsIntegral ℤ ϑ_L := isIntegral_trans _ hϑ_intOK
    haveI : NumberField L := ⟨⟩
    exact ⟨hfd_QL, ⟨ϑ_L, hϑ_intZ⟩, hfin_QL, rfl, hϑ_sq_L, hadj_K⟩
  obtain ⟨hfdL, θ₁_O, hfinL, _, hsq₁_O, hadj₁⟩ := hgen θ₁ α₁ hL₁ hsq₁
  haveI : FiniteDimensional ℚ L := hfdL
  haveI : NumberField L := ⟨⟩
  obtain ⟨_, θ₂_O, _, _, hsq₂_O, hadj₂⟩ := hgen θ₂ α₂ hL₂ hsq₂
  haveI : Module.Finite K L := FiniteDimensional.right ℚ K L
  exact ⟨hfdL, hfinL, fun p hp hp_discr =>
    quadratic_pair_prime_dvd_discr K L hΔ hΔ_diffK α₁ α₂ μ₁ μ₂ hcomb
      θ₁_O θ₂_O hsq₁_O hadj₁ hsq₂_O hadj₂ hp hp_discr⟩

private lemma kummer_quadratic_same_field
    (e : ℂ) {θ₁ θ₂ : ℂ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    {a₁ a₂ : IntermediateField.adjoin ℚ ({e} : Set ℂ)}
    (hsq₁ : θ₁ ^ 2 = (a₁ : ℂ)) (hsq₂ : θ₂ ^ 2 = (a₂ : ℂ))
    (hL : IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ) =
      IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ)) :
    ∃ c : IntermediateField.adjoin ℚ ({e} : Set ℂ), c ≠ 0 ∧ a₁ = c ^ 2 * a₂ := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e} : Set ℂ)
  by_cases hmem₁ : θ₁ ∈ K
  · have hL_le : IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hze | hz2
      · rw [hze]; exact IntermediateField.mem_adjoin_simple_self ℚ e
      · rw [Set.mem_singleton_iff.mp hz2]; exact hmem₁
    have hmem₂ : θ₂ ∈ K := by
      have h2 : θ₂ ∈ IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ) :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      rw [← hL] at h2
      exact hL_le h2
    let u₁ : K := ⟨θ₁, hmem₁⟩
    let u₂ : K := ⟨θ₂, hmem₂⟩
    have hu₁_ne : u₁ ≠ 0 := fun h0 => hθ₁ (congrArg Subtype.val h0)
    have hu₂_ne : u₂ ≠ 0 := fun h0 => hθ₂ (congrArg Subtype.val h0)
    refine ⟨u₁ / u₂, div_ne_zero hu₁_ne hu₂_ne, ?_⟩
    apply Subtype.ext
    change (a₁ : ℂ) = (θ₁ / θ₂) ^ 2 * (a₂ : ℂ)
    rw [← hsq₁, ← hsq₂]
    field_simp
  · let Q_K : K[X] := X ^ 2 - C a₁
    have hQ_mon : Q_K.Monic := monic_X_pow_sub_C a₁ two_ne_zero
    have hQ_deg : Q_K.natDegree = 2 := natDegree_X_pow_sub_C
    have hθ₁_int : IsIntegral K θ₁ := by
      refine ⟨Q_K, hQ_mon, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      change θ₁ ^ 2 - (a₁ : ℂ) = 0
      rw [hsq₁, sub_self]
    let E_K : IntermediateField K ℂ := IntermediateField.adjoin K ({θ₁} : Set ℂ)
    have hL_le_E : IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ) ≤ E_K.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hze | hz2
      · rw [hze]
        let e_K : K := ⟨e, IntermediateField.mem_adjoin_simple_self ℚ e⟩
        exact E_K.algebraMap_mem e_K
      · rw [Set.mem_singleton_iff.mp hz2]
        exact IntermediateField.mem_adjoin_simple_self K θ₁
    have hθ₂_E : θ₂ ∈ E_K.toSubalgebra := by
      have h2 : θ₂ ∈ IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ) :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      rw [← hL] at h2
      exact hL_le_E h2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ₁_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hθ₂_E
    obtain ⟨P, hP⟩ := hθ₂_E
    change Polynomial.aeval θ₁ P = θ₂ at hP
    let r : K[X] := P %ₘ Q_K
    let u : K := r.coeff 0
    let v : K := r.coeff 1
    have hr_eq : r = C u + C v * X := by
      have hlt : r.natDegree < 2 ∨ r = 0 := by
        by_cases hr0 : r = 0
        · exact Or.inr hr0
        · left
          have hdeg_lt := Polynomial.degree_modByMonic_lt P hQ_mon
          have hr_deg : r.degree = (r.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hr0
          have hQ_deg' : Q_K.degree = (2 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]; rfl
          change r.degree < Q_K.degree at hdeg_lt
          rw [hr_deg, hQ_deg'] at hdeg_lt
          exact WithBot.coe_lt_coe.mp hdeg_lt
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | n'
      · simp [u]
      · simp [v]
      · have h_rhs : (C u + C v * X).coeff (n' + 2) = 0 := by
          have hd : (C u + C v * X).natDegree ≤ 1 := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · rw [natDegree_C]; exact Nat.zero_le 1
            · exact (natDegree_C_mul_le _ _).trans (by simp)
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h_rhs]
        rcases hlt with hdeg2 | hr0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · simp [hr0]
    have huv : θ₂ = (u : ℂ) + (v : ℂ) * θ₁ := by
      have hdiv := Polynomial.modByMonic_add_div P Q_K
      have hQ0 : Polynomial.aeval θ₁ Q_K = 0 := by
        dsimp only [Q_K]
        simp only [map_sub, map_pow, aeval_X, aeval_C]
        change θ₁ ^ 2 - (a₁ : ℂ) = 0
        rw [hsq₁, sub_self]
      have hre : Polynomial.aeval θ₁ r = θ₂ := by
        have := congrArg (Polynomial.aeval θ₁) hdiv
        dsimp only [r]
        rw [← hP]
        simpa [map_add, map_mul, hQ0] using this
      rw [← hre, hr_eq]
      simp only [map_add, map_mul, aeval_C, aeval_X]
      rfl
    have h2uv_mem : ((2 * u * v : K) : ℂ) * θ₁ ∈ K := by
      have hprod : ((2 * u * v : K) : ℂ) * θ₁ = (a₂ : ℂ) - ((u ^ 2 + v ^ 2 * a₁ : K) : ℂ) := by
        change 2 * (u : ℂ) * (v : ℂ) * θ₁ = (a₂ : ℂ) - ((u : ℂ) ^ 2 + (v : ℂ) ^ 2 * (a₁ : ℂ))
        have hsq : θ₂ ^ 2 = ((u : ℂ) + (v : ℂ) * θ₁) ^ 2 := by rw [huv]
        rw [← hsq₂, hsq]
        linear_combination -(v : ℂ) ^ 2 * hsq₁
      rw [hprod]
      exact K.sub_mem a₂.2 (u ^ 2 + v ^ 2 * a₁).2
    have h2uv_zero : (2 : K) * u * v = 0 := by
      by_contra hne
      have hinv : (((2 * u * v : K)⁻¹ : K) : ℂ) * (((2 * u * v : K) : ℂ) * θ₁) ∈ K :=
        K.mul_mem ((2 * u * v : K)⁻¹).2 h2uv_mem
      have hneC : ((2 * u * v : K) : ℂ) ≠ 0 := fun h => hne (Subtype.ext h)
      have hcancel : (((2 * u * v : K)⁻¹ : K) : ℂ) * (((2 * u * v : K) : ℂ) * θ₁) = θ₁ := by
        change ((2 * u * v : K) : ℂ)⁻¹ * (((2 * u * v : K) : ℂ) * θ₁) = θ₁
        rw [← mul_assoc, inv_mul_cancel₀ hneC, one_mul]
      rw [hcancel] at hinv
      exact hmem₁ hinv
    have huv0 : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.mp h2uv_zero with h2u | hv
      · exact Or.inl ((mul_eq_zero.mp h2u).resolve_left two_ne_zero)
      · exact Or.inr hv
    rcases huv0 with hu0 | hv0
    · have hθ₂_eq : θ₂ = (v : ℂ) * θ₁ := by rw [huv, hu0]; simp
      have hv_ne : v ≠ 0 := fun hv0 => hθ₂ (by simp [hθ₂_eq, hv0])
      refine ⟨v⁻¹, inv_ne_zero hv_ne, ?_⟩
      apply Subtype.ext
      change (a₁ : ℂ) = ((v : ℂ)⁻¹) ^ 2 * (a₂ : ℂ)
      have hvC : (v : ℂ) ≠ 0 := fun h => hv_ne (Subtype.ext h)
      rw [← hsq₁, ← hsq₂, hθ₂_eq]
      field_simp
    · exfalso
      have hθ₂_K : θ₂ ∈ K := by rw [huv, hv0]; simp [u.2]
      have hL₂_le : IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ) ≤ K := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hze | hz2
        · rw [hze]; exact IntermediateField.mem_adjoin_simple_self ℚ e
        · rw [Set.mem_singleton_iff.mp hz2]; exact hθ₂_K
      have h1 : θ₁ ∈ IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ) :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      rw [hL] at h1
      exact hmem₁ (hL₂_le h1)

private def descentValC {B : ℤ} (A : ℤ) (e : ℂ) : (shortWeierstrass A B).toAffine.Point → ℂ
  | .zero => 1
  | .some x _ _ => if (x : ℂ) = e then 3 * e ^ 2 + (A : ℂ) else (x : ℂ) - e

private lemma descentValC_mem {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) :
    descentValC (B := B) A e P ∈ IntermediateField.adjoin ℚ ({e} : Set ℂ) := by
  let K := IntermediateField.adjoin ℚ ({e} : Set ℂ)
  have heK : e ∈ K := IntermediateField.mem_adjoin_simple_self ℚ e
  rcases P with _ | ⟨x, y, _⟩
  · exact K.one_mem
  · dsimp only [descentValC]
    split_ifs
    · exact K.add_mem (K.mul_mem (K.algebraMap_mem 3) (K.pow_mem heK 2))
        (K.algebraMap_mem (A : ℚ))
    · exact K.sub_mem (K.algebraMap_mem x) heK

private def descentVal {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) :
    IntermediateField.adjoin ℚ ({e} : Set ℂ) :=
  ⟨descentValC (B := B) A e P, descentValC_mem e P⟩

private lemma descentValC_ne_zero {A B : ℤ} {e : ℂ}
    (hderiv_ne : 3 * e ^ 2 + (A : ℂ) ≠ 0)
    (P : (shortWeierstrass A B).toAffine.Point) :
    descentValC (B := B) A e P ≠ 0 := by
  rcases P with _ | ⟨x, y, _⟩
  · exact one_ne_zero
  · dsimp only [descentValC]
    split_ifs with hxe
    · exact hderiv_ne
    · exact sub_ne_zero.mpr hxe

private lemma exists_complex_sq_eq (z : ℂ) : ∃ θ : ℂ, θ ^ 2 = z := by
  let P : ℂ[X] := X ^ 2 - C z
  have hdeg : P.degree = 2 := by
    dsimp only [P]
    rw [degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  obtain ⟨θ, hθ⟩ := Complex.exists_root (f := P) (by rw [hdeg]; norm_num)
  refine ⟨θ, ?_⟩
  have h0 : θ ^ 2 - z = 0 := by simpa [P, IsRoot.def] using hθ
  linear_combination h0

private def descentSqrt {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) : ℂ :=
  (exists_complex_sq_eq (descentValC (B := B) A e P)).choose

private lemma descentSqrt_sq {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) :
    (descentSqrt (B := B) e P) ^ 2 = (descentVal (B := B) e P : ℂ) :=
  (exists_complex_sq_eq (descentValC (B := B) A e P)).choose_spec

private lemma descentSqrt_ne_zero {A B : ℤ} {e : ℂ}
    (hderiv_ne : 3 * e ^ 2 + (A : ℂ) ≠ 0)
    (P : (shortWeierstrass A B).toAffine.Point) :
    descentSqrt (B := B) e P ≠ 0 := by
  intro h0
  apply descentValC_ne_zero (B := B) hderiv_ne P
  have hsq := descentSqrt_sq (B := B) e P
  rw [h0, zero_pow two_ne_zero] at hsq
  exact hsq.symm

private def descentField {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({e, descentSqrt (B := B) e P} : Set ℂ)

private lemma shortWeierstrass_point_eq {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  dsimp only [shortWeierstrass] at heq
  linarith

private lemma descentField_finrank_and_unramified
    {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (hmin : IsScalingMinimal A B)
    {e : ℂ} (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0)
    (hderiv_ne : 3 * e ^ 2 + (A : ℂ) ≠ 0)
    (hcofac : (3 * e ^ 2 + (A : ℂ)) *
        (6 * (A : ℂ) * e ^ 2 - 9 * (B : ℂ) * e + 4 * (A : ℂ) ^ 2) =
          (negCubicDiscr A B : ℂ))
    (P : (shortWeierstrass A B).toAffine.Point) :
    letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
    let L := descentField (B := B) e P
    ∃ (_ : FiniteDimensional ℚ L),
      Module.finrank ℚ L ≤ 6 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr L _ ⟨⟩ →
        p ∣ 6 * ellipticConductorRadical (shortWeierstrass A B) := by
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e} : Set ℂ)
  obtain ⟨hfdK, hfinK, he_intZ⟩ := cubicRootField_fd_and_finrank he
  haveI : FiniteDimensional ℚ K := hfdK
  haveI : NumberField K := ⟨⟩
  let e_K : K := ⟨e, IntermediateField.mem_adjoin_simple_self ℚ e⟩
  let e_O : 𝓞 K := ⟨e_K, he_intZ⟩
  let θ := descentSqrt (B := B) e P
  have hθ_ne : θ ≠ 0 := descentSqrt_ne_zero (B := B) hderiv_ne P
  have hθ_sq : θ ^ 2 = descentValC (B := B) A e P := descentSqrt_sq (B := B) e P
  suffices hmain :
      ∃ (_ : FiniteDimensional ℚ (descentField (B := B) e P)),
        Module.finrank ℚ (descentField (B := B) e P) ≤ 6 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr (descentField (B := B) e P) _ ⟨⟩ →
          p = 2 ∨ (p : ℤ) ∣ negCubicDiscr A B by
    obtain ⟨hfdL, hfinL, hdiscrL⟩ := hmain
    refine ⟨hfdL, hfinL, fun p hp hp_dvd => ?_⟩
    rcases hdiscrL p hp hp_dvd with hp2 | hpΔ
    · exact prime_dvd_six_mul_conductorRadical_of_scalingMinimal hΔ hmin hp (Or.inl hp2)
    · exact prime_dvd_six_mul_conductorRadical_of_scalingMinimal hΔ hmin hp (Or.inr (Or.inr hpΔ))
  rcases P with _ | ⟨x, y, hxy⟩
  · refine adjoin_quadratic_finrank_and_discr hΔ he hcofac rfl rfl hfdK
      ⟨1, 1, (negCubicDiscr A B : 𝓞 K), 0, ?_, ?_, by simp⟩
    · simpa [descentValC] using hθ_sq
    · simpa [descentValC] using hθ_sq
  · have hcurve : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := shortWeierstrass_point_eq hxy
    by_cases hy0 : y = 0
    · have hx_cub : x ^ 3 + (A : ℚ) * x + (B : ℚ) = 0 := by rw [← hcurve, hy0, zero_pow two_ne_zero]
      have hx_int : IsIntegral ℤ x := by
        let P_Z : ℤ[X] := X ^ 3 + C A * X + C B
        refine ⟨P_Z, (cubic_degree_and_monic ℤ A B).2.1, ?_⟩
        change aeval x P_Z = 0
        simpa [P_Z, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C, eq_intCast] using hx_cub
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_int
      have hrQ : (r : ℚ) = x := hr
      have hr_cub : (r : ℂ) ^ 3 + (A : ℂ) * (r : ℂ) + (B : ℂ) = 0 := by
        have hQ : ((r : ℚ) ^ 3 + (A : ℚ) * (r : ℚ) + (B : ℚ) : ℚ) = 0 := by rwa [hrQ]
        exact_mod_cast hQ
      by_cases hre : (r : ℂ) = e
      · have hval : descentValC (B := B) A e (.some x y hxy) = 3 * e ^ 2 + (A : ℂ) := by
          have hxe : (x : ℂ) = e := by rw [← hrQ]; exact_mod_cast hre
          simp [descentValC, hxe]
        let α_O : 𝓞 K := (3 : 𝓞 K) * e_O ^ 2 + (A : 𝓞 K)
        let μ_O : 𝓞 K :=
          (6 : 𝓞 K) * (A : 𝓞 K) * e_O ^ 2 - (9 : 𝓞 K) * (B : 𝓞 K) * e_O + (4 : 𝓞 K) * (A : 𝓞 K) ^ 2
        have hcomb : μ_O * α_O + 0 * α_O = (negCubicDiscr A B : 𝓞 K) := by
          apply FaithfulSMul.algebraMap_injective (𝓞 K) K
          apply Subtype.ext
          change _ = (negCubicDiscr A B : ℂ)
          dsimp only [α_O, μ_O]
          push_cast
          change (6 * (A : ℂ) * e ^ 2 - 9 * (B : ℂ) * e + 4 * (A : ℂ) ^ 2) *
              (3 * e ^ 2 + (A : ℂ)) + 0 * (3 * e ^ 2 + (A : ℂ)) = (negCubicDiscr A B : ℂ)
          linear_combination hcofac
        have hsq_O : θ ^ 2 = (((α_O : 𝓞 K) : K) : ℂ) := by
          rw [hθ_sq, hval]
          dsimp only [α_O]; push_cast; rfl
        exact adjoin_quadratic_finrank_and_discr hΔ he hcofac rfl rfl hfdK
          ⟨α_O, α_O, μ_O, 0, hsq_O, hsq_O, hcomb⟩
      · have hxe : (x : ℂ) ≠ e := by
          have : (x : ℂ) = (r : ℂ) := by rw [← hrQ]; norm_cast
          rwa [this]
        have hval : descentValC (B := B) A e (.some x y hxy) = (r : ℂ) - e := by
          have hxr : (x : ℂ) = (r : ℂ) := by rw [← hrQ]; norm_cast
          dsimp only [descentValC]
          simp only [hxr, hre, ↓reduceIte]
        have hquad_zero : (r : ℂ) ^ 2 + (r : ℂ) * e + e ^ 2 + (A : ℂ) = 0 := by
          have hdiff : ((r : ℂ) - e) * ((r : ℂ) ^ 2 + (r : ℂ) * e + e ^ 2 + (A : ℂ)) = 0 := by
            linear_combination hr_cub - he
          exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hre)
        have hrcofac : ((r : ℂ) - e) *
            ((2 * (r : ℂ) + e) *
              (6 * (A : ℂ) * (r : ℂ) ^ 2 - 9 * (B : ℂ) * (r : ℂ) + 4 * (A : ℂ) ^ 2)) =
              (negCubicDiscr A B : ℂ) := by
          dsimp only [negCubicDiscr]
          push_cast
          linear_combination
            (18 * (A : ℂ) * (r : ℂ) - 27 * (B : ℂ)) * hr_cub -
              (6 * (A : ℂ) * (r : ℂ) ^ 2 - 9 * (B : ℂ) * (r : ℂ) + 4 * (A : ℂ) ^ 2) * hquad_zero
        let α_O : 𝓞 K := (r : 𝓞 K) - e_O
        let μ_O : 𝓞 K :=
          ((2 : 𝓞 K) * (r : 𝓞 K) + e_O) *
            ((6 : 𝓞 K) * (A : 𝓞 K) * (r : 𝓞 K) ^ 2 - (9 : 𝓞 K) * (B : 𝓞 K) * (r : 𝓞 K) +
              (4 : 𝓞 K) * (A : 𝓞 K) ^ 2)
        have hcomb : μ_O * α_O + 0 * α_O = (negCubicDiscr A B : 𝓞 K) := by
          apply FaithfulSMul.algebraMap_injective (𝓞 K) K
          apply Subtype.ext
          change _ = (negCubicDiscr A B : ℂ)
          dsimp only [α_O, μ_O]; push_cast
          change ((2 * (r : ℂ) + e) *
              (6 * (A : ℂ) * (r : ℂ) ^ 2 - 9 * (B : ℂ) * (r : ℂ) + 4 * (A : ℂ) ^ 2)) *
              ((r : ℂ) - e) + 0 * ((r : ℂ) - e) = (negCubicDiscr A B : ℂ)
          linear_combination hrcofac
        have hsq_O : θ ^ 2 = (((α_O : 𝓞 K) : K) : ℂ) := by
          rw [hθ_sq, hval]; dsimp only [α_O]; push_cast; rfl
        exact adjoin_quadratic_finrank_and_discr hΔ he hcofac rfl rfl hfdK
          ⟨α_O, α_O, μ_O, 0, hsq_O, hsq_O, hcomb⟩
    · -- y ≠ 0: reduced form x = r / d^2, y = s / d^3 (s ≠ 0, gcd(r, d) = 1)!
      obtain ⟨r, s, d, hd_pos, hcop_rd, hx_eq, hy_eq, hs2_eq⟩ := rat_weierstrass_reduced_form hcurve
      have hs_ne : s ≠ 0 := fun hs0 => hy0 (by simp [hy_eq, hs0])
      have hxe : (x : ℂ) ≠ e := by
        intro hxe
        have hyC : (y : ℂ) ^ 2 = 0 := by
          have hC : (y : ℂ) ^ 2 = (x : ℂ) ^ 3 + (A : ℂ) * (x : ℂ) + (B : ℂ) := by
            exact_mod_cast hcurve
          rw [hC, hxe, he]
        exact hy0 (by exact_mod_cast sq_eq_zero_iff.mp hyC)
      have hval : descentValC (B := B) A e (.some x y hxy) = (x : ℂ) - e := by
        simp [descentValC, hxe]
      let θ₁ : ℂ := (d : ℂ) * θ
      have hθ₁_ne : θ₁ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') hθ_ne
      let θ₂ : ℂ := (s : ℂ) / θ₁
      let α₁ : 𝓞 K := (r : 𝓞 K) - (d : 𝓞 K) ^ 2 * e_O
      let α₂ : 𝓞 K := (r : 𝓞 K) ^ 2 + (d : 𝓞 K) ^ 2 * e_O * (r : 𝓞 K) +
        (d : 𝓞 K) ^ 4 * (e_O ^ 2 + (A : 𝓞 K))
      have hsq₁ : θ₁ ^ 2 = (((α₁ : 𝓞 K) : K) : ℂ) := by
        dsimp only [θ₁, α₁]
        rw [mul_pow, hθ_sq, hval, hx_eq]
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        push_cast
        change (d : ℂ) ^ 2 * ((r : ℂ) / (d : ℂ) ^ 2 - e) = (r : ℂ) - (d : ℂ) ^ 2 * e
        rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hdC)]
      have hα₁₂ : α₁ * α₂ = (s : 𝓞 K) ^ 2 := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        apply Subtype.ext
        dsimp only [α₁, α₂]
        push_cast
        have hs2C : (s : ℂ) ^ 2 = (r : ℂ) ^ 3 + (A : ℂ) * (r : ℂ) * (d : ℂ) ^ 4 +
            (B : ℂ) * (d : ℂ) ^ 6 := by exact_mod_cast hs2_eq
        change ((r : ℂ) - (d : ℂ) ^ 2 * e) *
          ((r : ℂ) ^ 2 + (d : ℂ) ^ 2 * e * (r : ℂ) + (d : ℂ) ^ 4 * (e ^ 2 + (A : ℂ))) = (s : ℂ) ^ 2
        rw [hs2C]
        linear_combination -(d : ℂ) ^ 6 * he
      have hsq₂ : θ₂ ^ 2 = (((α₂ : 𝓞 K) : K) : ℂ) := by
        dsimp only [θ₂]
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hθ₁_ne), hsq₁]
        have hC : (((α₁ * α₂ : 𝓞 K) : K) : ℂ) = ((((s : 𝓞 K) ^ 2 : 𝓞 K) : K) : ℂ) := by
          rw [hα₁₂]
        have hs_coe : ((((s : 𝓞 K) ^ 2 : 𝓞 K) : K) : ℂ) = (s : ℂ) ^ 2 := by simp
        rw [hs_coe] at hC
        push_cast at hC
        linear_combination -hC
      have hL₁ : descentField (B := B) e (.some x y hxy) =
          IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ) := by
        apply le_antisymm
        · rw [descentField, IntermediateField.adjoin_le_iff]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hze | hz2
          · rw [hze]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
          · rw [Set.mem_singleton_iff.mp hz2]
            change θ ∈ _
            have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            have hθ_eq : θ = ((d : ℚ)⁻¹ : ℚ) * θ₁ := by
              dsimp only [θ₁]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ hdC, one_mul]
            rw [hθ_eq]
            exact (IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ)).mul_mem
              ((IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ)).algebraMap_mem _)
              (IntermediateField.subset_adjoin ℚ _ (by simp))
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hze | hz2
          · rw [hze]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
          · rw [Set.mem_singleton_iff.mp hz2]
            dsimp only [θ₁]
            exact (descentField (B := B) e (.some x y hxy)).mul_mem
              (by simp)
              (IntermediateField.subset_adjoin ℚ _ (by simp [θ]))
      have hL₂ : descentField (B := B) e (.some x y hxy) =
          IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ) := by
        rw [hL₁]
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hze | hz2
          · rw [hze]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
          · rw [Set.mem_singleton_iff.mp hz2]
            have hsC : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs_ne
            have hθ₂_ne : θ₂ ≠ 0 := div_ne_zero hsC hθ₁_ne
            have hθ₁_eq : θ₁ = ((s : ℚ) : ℂ) * θ₂⁻¹ := by
              dsimp only [θ₂]; push_cast; field_simp
            rw [hθ₁_eq]
            exact (IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ)).mul_mem
              ((IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ)).algebraMap_mem (s : ℚ))
              ((IntermediateField.adjoin ℚ ({e, θ₂} : Set ℂ)).inv_mem
                (IntermediateField.subset_adjoin ℚ _ (by simp)))
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hze | hz2
          · rw [hze]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
          · rw [Set.mem_singleton_iff.mp hz2]
            dsimp only [θ₂]
            exact (IntermediateField.adjoin ℚ ({e, θ₁} : Set ℂ)).div_mem
              (by simp)
              (IntermediateField.subset_adjoin ℚ _ (by simp))
      -- Bezout combination μ₁ * α₁ + μ₂ * α₂ = negCubicDiscr A B in 𝓞 K
      obtain ⟨u₀, v₀, huv₀⟩ := hcop_rd
      -- In 𝓞 K, r = α₁ + d^2 * e_O, so u₀ * r + v₀ * d = 1 gives IsCoprime α₁ ((d : 𝓞 K) ^ 4)!
      have hcop_αd : IsCoprime α₁ ((d : 𝓞 K) ^ 4) := by
        refine (IsCoprime.pow_right (n := 4) ?_)
        refine ⟨(u₀ : 𝓞 K), (u₀ : 𝓞 K) * (d : 𝓞 K) * e_O + (v₀ : 𝓞 K), ?_⟩
        dsimp only [α₁]
        have h1 : ((u₀ * r + v₀ * (d : ℤ) : ℤ) : 𝓞 K) = 1 := by rw [huv₀]; simp
        push_cast at h1
        linear_combination h1
      obtain ⟨ξ, η, hξη⟩ := hcop_αd
      let γ_O : 𝓞 K :=
        (6 : 𝓞 K) * (A : 𝓞 K) * e_O ^ 2 - (9 : 𝓞 K) * (B : 𝓞 K) * e_O + (4 : 𝓞 K) * (A : 𝓞 K) ^ 2
      have hβ_rel : α₂ - (α₁ + (3 : 𝓞 K) * (d : 𝓞 K) ^ 2 * e_O) * α₁ =
          (d : 𝓞 K) ^ 4 * ((3 : 𝓞 K) * e_O ^ 2 + (A : 𝓞 K)) := by
        dsimp only [α₁, α₂]; ring
      have hΔ_O : ((3 : 𝓞 K) * e_O ^ 2 + (A : 𝓞 K)) * γ_O = (negCubicDiscr A B : 𝓞 K) := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        apply Subtype.ext
        change _ = (negCubicDiscr A B : ℂ)
        dsimp only [γ_O]; push_cast
        exact hcofac
      let μ₁ : 𝓞 K :=
        ξ * (negCubicDiscr A B : 𝓞 K) - η * γ_O * (α₁ + (3 : 𝓞 K) * (d : 𝓞 K) ^ 2 * e_O)
      let μ₂ : 𝓞 K := η * γ_O
      have hcomb : μ₁ * α₁ + μ₂ * α₂ = (negCubicDiscr A B : 𝓞 K) := by
        dsimp only [μ₁, μ₂]
        linear_combination
          (negCubicDiscr A B : 𝓞 K) * hξη + η * γ_O * hβ_rel + η * (d : 𝓞 K) ^ 4 * hΔ_O
      exact adjoin_quadratic_finrank_and_discr hΔ he hcofac hL₁ hL₂ hfdK
        ⟨α₁, α₂, μ₁, μ₂, hsq₁, hsq₂, hcomb⟩

private lemma descentVal_neg {A B : ℤ} (e : ℂ)
    (P : (shortWeierstrass A B).toAffine.Point) :
    descentVal (B := B) e (-P) = descentVal (B := B) e P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Affine.Point.neg_some]
    rfl

private lemma cancel_linear_factor_at_e {e a b c₁ c₀ : ℂ}
    (h : ∀ z : ℂ, (z - e) * ((z - a) * (z - b) - (z ^ 2 + c₁ * z + c₀)) = 0) :
    (a - e) * (b - e) = e ^ 2 + c₁ * e + c₀ := by
  have h1 := h (e + 1)
  have h2 := h (e + 2)
  have h1' : ((e + 1 - a) * (e + 1 - b) - ((e + 1) ^ 2 + c₁ * (e + 1) + c₀)) = 0 := by
    have : (e + 1 - e) = 1 := by ring
    rw [this, one_mul] at h1
    exact h1
  have h2' : ((e + 2 - a) * (e + 2 - b) - ((e + 2) ^ 2 + c₁ * (e + 2) + c₀)) = 0 := by
    have : (e + 2 - e) = (2 : ℂ) := by ring
    rw [this] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  linear_combination 2 * h1' - h2'

private lemma descentVal_mul_sq {A B : ℤ} {e : ℂ}
    (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0)
    (hderiv_ne : 3 * e ^ 2 + (A : ℂ) ≠ 0)
    (P₁ P₂ : (shortWeierstrass A B).toAffine.Point) :
    ∃ c : IntermediateField.adjoin ℚ ({e} : Set ℂ),
      c ≠ 0 ∧
      descentVal (B := B) e (P₁ + P₂) * descentVal (B := B) e P₁ * descentVal (B := B) e P₂ =
        c ^ 2 := by
  let K := IntermediateField.adjoin ℚ ({e} : Set ℂ)
  have heK : e ∈ K := IntermediateField.mem_adjoin_simple_self ℚ e
  have hval_ne : ∀ P, descentVal (B := B) e P ≠ 0 := fun P h0 =>
    descentValC_ne_zero (B := B) hderiv_ne P (congrArg Subtype.val h0)
  rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
  · refine ⟨descentVal (B := B) e P₂, hval_ne P₂, ?_⟩
    have h0 : descentVal (B := B) e (0 : (shortWeierstrass A B).toAffine.Point) = 1 :=
      Subtype.ext rfl
    change descentVal (B := B) e (0 + P₂) * descentVal (B := B) e 0 * descentVal (B := B) e P₂ = _
    rw [zero_add, h0]; ring
  rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
  · refine ⟨descentVal (B := B) e (.some x₁ y₁ h₁), hval_ne _, ?_⟩
    have h0 : descentVal (B := B) e (0 : (shortWeierstrass A B).toAffine.Point) = 1 :=
      Subtype.ext rfl
    change descentVal (B := B) e (Affine.Point.some x₁ y₁ h₁ + 0) *
        descentVal (B := B) e (Affine.Point.some x₁ y₁ h₁) * descentVal (B := B) e 0 = _
    rw [add_zero, h0]; ring
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrass A B).toAffine.negY x₂ y₂
  · refine ⟨descentVal (B := B) e (.some x₁ y₁ h₁), hval_ne _, ?_⟩
    have hsum0 : (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = 0 :=
      Affine.Point.add_of_Y_eq hxy.1 hxy.2
    have h0 : descentVal (B := B) e (0 : (shortWeierstrass A B).toAffine.Point) = 1 :=
      Subtype.ext rfl
    have h12 : descentVal (B := B) e (.some x₂ y₂ h₂) = descentVal (B := B) e (.some x₁ y₁ h₁) := by
      apply Subtype.ext
      dsimp only [descentVal, descentValC]
      rw [hxy.1]
    rw [hsum0, h0, h12]; ring
  · have hsum_eq : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ =
        Affine.Point.some
          ((shortWeierstrass A B).toAffine.addX x₁ x₂
            ((shortWeierstrass A B).toAffine.slope x₁ x₂ y₁ y₂))
          ((shortWeierstrass A B).toAffine.addY x₁ x₂ y₁
            ((shortWeierstrass A B).toAffine.slope x₁ x₂ y₁ y₂))
          ((shortWeierstrass A B).toAffine.nonsingular_add h₁ h₂ hxy) :=
      Affine.Point.add_some hxy
    let ℓ : ℚ := (shortWeierstrass A B).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ : ℚ := (shortWeierstrass A B).toAffine.addX x₁ x₂ ℓ
    let y₃ : ℚ := (shortWeierstrass A B).toAffine.addY x₁ x₂ y₁ ℓ
    let h₃ : (shortWeierstrass A B).toAffine.Nonsingular x₃ y₃ :=
      (shortWeierstrass A B).toAffine.nonsingular_add h₁ h₂ hxy
    let m : ℚ := y₁ - ℓ * x₁
    have hx₃_eq : x₃ = ℓ ^ 2 - x₁ - x₂ := by
      dsimp only [x₃]
      simp [Affine.addX, shortWeierstrass]
    have hy₁_eq : y₁ ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ + (B : ℚ) := shortWeierstrass_point_eq h₁
    have hy₂_eq : y₂ ^ 2 = x₂ ^ 3 + (A : ℚ) * x₂ + (B : ℚ) := shortWeierstrass_point_eq h₂
    have hc₁_c₀ :
        x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (A : ℚ) - 2 * ℓ * m ∧
        -x₁ * x₂ * x₃ = (B : ℚ) - m ^ 2 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (shortWeierstrass A B).toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
        have hy_same : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        subst hx
        have hy_ne0 : y₁ ≠ 0 := by
          intro hy0
          apply hy
          simp [Affine.negY, shortWeierstrass, hy0, ← hy_same]
        have h2y : (2 : ℚ) * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy_ne0
        have hℓ_eq : ℓ = (3 * x₁ ^ 2 + (A : ℚ)) / (2 * y₁) := by
          dsimp only [ℓ]
          subst hy_same
          rw [Affine.slope_of_Y_ne rfl hy]
          simp only [Affine.negY, shortWeierstrass, mul_zero, zero_mul, add_zero, sub_zero,
            sub_neg_eq_add]
          ring
        have hℓ_mul : 2 * y₁ * ℓ = 3 * x₁ ^ 2 + (A : ℚ) := by
          rw [hℓ_eq, mul_div_cancel₀ _ h2y]
        constructor
        · rw [hx₃_eq]; dsimp only [m]
          linear_combination hℓ_mul
        · rw [hx₃_eq]; dsimp only [m]
          linear_combination hy₁_eq - x₁ * hℓ_mul
      · have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := by
          dsimp only [ℓ]
          rw [Affine.slope_of_X_ne hx]
        have hℓ_mul : (x₁ - x₂) * ℓ = y₁ - y₂ := by
          rw [hℓ_eq, mul_div_cancel₀ _ hdx]
        constructor
        · apply mul_left_cancel₀ hdx
          rw [hx₃_eq]; dsimp only [m]
          linear_combination -(ℓ * (x₁ - x₂) - (y₁ + y₂)) * hℓ_mul + hy₁_eq - hy₂_eq
        · apply mul_left_cancel₀ hdx
          rw [hx₃_eq]; dsimp only [m]
          linear_combination x₁ * (ℓ * (x₁ - x₂) - (y₁ + y₂)) * hℓ_mul + x₁ * hy₂_eq - x₂ * hy₁_eq
    have hpoly : ∀ z : ℂ,
        (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ)) =
          (z ^ 3 + (A : ℂ) * z + (B : ℂ)) - ((ℓ : ℂ) * z + (m : ℂ)) ^ 2 := by
      intro z
      have h0C : (x₃ : ℂ) = (ℓ : ℂ) ^ 2 - (x₁ : ℂ) - (x₂ : ℂ) := by exact_mod_cast hx₃_eq
      have h1C : (x₁ : ℂ) * (x₂ : ℂ) + (x₂ : ℂ) * (x₃ : ℂ) + (x₃ : ℂ) * (x₁ : ℂ) =
          (A : ℂ) - 2 * (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hc₁_c₀.1
      have h2C : -(x₁ : ℂ) * (x₂ : ℂ) * (x₃ : ℂ) = (B : ℂ) - (m : ℂ) ^ 2 := by
        exact_mod_cast hc₁_c₀.2
      linear_combination -z ^ 2 * h0C + z * h1C + h2C
    rw [hsum_eq]
    by_cases hline0 : (ℓ : ℂ) * e + (m : ℂ) = 0
    · have hm_eq : (m : ℂ) = -(ℓ : ℂ) * e := by linear_combination hline0
      have hfac_e : ∀ z : ℂ,
          (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ)) =
            (z - e) * (z ^ 2 + (e - (ℓ : ℂ) ^ 2) * z + (e ^ 2 + (A : ℂ) + (ℓ : ℂ) ^ 2 * e)) := by
        intro z
        rw [hpoly z, hm_eq]
        linear_combination he
      have hzero_at_e : (e - (x₁ : ℂ)) * (e - (x₂ : ℂ)) * (e - (x₃ : ℂ)) = 0 := by
        simpa using hfac_e e
      let c_deriv : K :=
        ⟨3 * e ^ 2 + (A : ℂ),
          K.add_mem (K.mul_mem (K.algebraMap_mem 3) (K.pow_mem heK 2))
            (K.algebraMap_mem (A : ℚ))⟩
      have hc_deriv_ne : c_deriv ≠ 0 := fun h => hderiv_ne (congrArg Subtype.val h)
      refine ⟨c_deriv, hc_deriv_ne, ?_⟩
      apply Subtype.ext
      change descentValC (B := B) A e (.some x₃ y₃ h₃) *
          descentValC (B := B) A e (.some x₁ y₁ h₁) *
          descentValC (B := B) A e (.some x₂ y₂ h₂) = (3 * e ^ 2 + (A : ℂ)) ^ 2
      have h123 : (x₁ : ℂ) = e ∨ (x₂ : ℂ) = e ∨ (x₃ : ℂ) = e := by
        rcases mul_eq_zero.mp hzero_at_e with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1).symm
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2).symm)
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3).symm)
      rcases h123 with hx1e | hx2e | hx3e
      · have hprod23 : ((x₂ : ℂ) - e) * ((x₃ : ℂ) - e) = 3 * e ^ 2 + (A : ℂ) := by
          have hc := cancel_linear_factor_at_e (e := e) (a := (x₂ : ℂ)) (b := (x₃ : ℂ))
            (c₁ := e - (ℓ : ℂ) ^ 2) (c₀ := e ^ 2 + (A : ℂ) + (ℓ : ℂ) ^ 2 * e) fun z => by
              have hz := hfac_e z; rw [hx1e] at hz; linear_combination hz
          linear_combination hc
        have hx2ne : (x₂ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod23, h]; ring)
        have hx3ne : (x₃ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod23, h]; ring)
        simp only [descentValC, hx1e, hx2ne, hx3ne, ↓reduceIte]
        calc ((x₃ : ℂ) - e) * (3 * e ^ 2 + (A : ℂ)) * ((x₂ : ℂ) - e)
            = (3 * e ^ 2 + (A : ℂ)) * (((x₂ : ℂ) - e) * ((x₃ : ℂ) - e)) := by ring
          _ = (3 * e ^ 2 + (A : ℂ)) ^ 2 := by rw [hprod23, ← sq]
      · have hprod13 : ((x₁ : ℂ) - e) * ((x₃ : ℂ) - e) = 3 * e ^ 2 + (A : ℂ) := by
          have hc := cancel_linear_factor_at_e (e := e) (a := (x₁ : ℂ)) (b := (x₃ : ℂ))
            (c₁ := e - (ℓ : ℂ) ^ 2) (c₀ := e ^ 2 + (A : ℂ) + (ℓ : ℂ) ^ 2 * e) fun z => by
              have hz := hfac_e z; rw [hx2e] at hz; linear_combination hz
          linear_combination hc
        have hx1ne : (x₁ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod13, h]; ring)
        have hx3ne : (x₃ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod13, h]; ring)
        simp only [descentValC, hx2e, hx1ne, hx3ne, ↓reduceIte]
        calc ((x₃ : ℂ) - e) * ((x₁ : ℂ) - e) * (3 * e ^ 2 + (A : ℂ))
            = (3 * e ^ 2 + (A : ℂ)) * (((x₁ : ℂ) - e) * ((x₃ : ℂ) - e)) := by ring
          _ = (3 * e ^ 2 + (A : ℂ)) ^ 2 := by rw [hprod13, ← sq]
      · have hprod12 : ((x₁ : ℂ) - e) * ((x₂ : ℂ) - e) = 3 * e ^ 2 + (A : ℂ) := by
          have hc := cancel_linear_factor_at_e (e := e) (a := (x₁ : ℂ)) (b := (x₂ : ℂ))
            (c₁ := e - (ℓ : ℂ) ^ 2) (c₀ := e ^ 2 + (A : ℂ) + (ℓ : ℂ) ^ 2 * e) fun z => by
              have hz := hfac_e z; rw [hx3e] at hz; linear_combination hz
          linear_combination hc
        have hx1ne : (x₁ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod12, h]; ring)
        have hx2ne : (x₂ : ℂ) ≠ e := fun h => hderiv_ne (by rw [← hprod12, h]; ring)
        simp only [descentValC, hx3e, hx1ne, hx2ne, ↓reduceIte]
        calc (3 * e ^ 2 + (A : ℂ)) * ((x₁ : ℂ) - e) * ((x₂ : ℂ) - e)
            = (3 * e ^ 2 + (A : ℂ)) * (((x₁ : ℂ) - e) * ((x₂ : ℂ) - e)) := by ring
          _ = (3 * e ^ 2 + (A : ℂ)) ^ 2 := by rw [hprod12, ← sq]
    · have hprod123 : ((x₁ : ℂ) - e) * ((x₂ : ℂ) - e) * ((x₃ : ℂ) - e) =
          ((ℓ : ℂ) * e + (m : ℂ)) ^ 2 := by
        have hpe := hpoly e
        rw [he, zero_sub] at hpe
        linear_combination -hpe
      have hprod_ne : ((x₁ : ℂ) - e) * ((x₂ : ℂ) - e) * ((x₃ : ℂ) - e) ≠ 0 := by
        rw [hprod123]; exact pow_ne_zero 2 hline0
      have hx1ne : (x₁ : ℂ) ≠ e :=
        sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
      have hx2ne : (x₂ : ℂ) ≠ e :=
        sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
      have hx3ne : (x₃ : ℂ) ≠ e :=
        sub_ne_zero.mp (right_ne_zero_of_mul hprod_ne)
      let c_line : K :=
        ⟨(ℓ : ℂ) * e + (m : ℂ),
          K.add_mem (K.mul_mem (K.algebraMap_mem ℓ) heK) (K.algebraMap_mem m)⟩
      have hc_line_ne : c_line ≠ 0 := fun h => hline0 (congrArg Subtype.val h)
      refine ⟨c_line, hc_line_ne, ?_⟩
      apply Subtype.ext
      change descentValC (B := B) A e (.some x₃ y₃ h₃) *
          descentValC (B := B) A e (.some x₁ y₁ h₁) *
          descentValC (B := B) A e (.some x₂ y₂ h₂) = ((ℓ : ℂ) * e + (m : ℂ)) ^ 2
      simp only [descentValC, hx1ne, hx2ne, hx3ne, ↓reduceIte]
      linear_combination hprod123

private lemma descentVal_sub_is_sq_of_same_field {A B : ℤ} {e : ℂ}
    (he : e ^ 3 + (A : ℂ) * e + (B : ℂ) = 0)
    (hderiv_ne : 3 * e ^ 2 + (A : ℂ) ≠ 0)
    {P₁ P₂ : (shortWeierstrass A B).toAffine.Point}
    (hsame : descentField (B := B) e P₁ = descentField (B := B) e P₂) :
    ∃ c : IntermediateField.adjoin ℚ ({e} : Set ℂ),
      c ≠ 0 ∧ descentVal (B := B) e (P₁ - P₂) = c ^ 2 := by
  dsimp only [descentField] at hsame
  obtain ⟨c₁, hc₁, hrel₁⟩ := kummer_quadratic_same_field e
    (θ₁ := descentSqrt (B := B) e P₁)
    (θ₂ := descentSqrt (B := B) e P₂)
    (a₁ := descentVal (B := B) e P₁)
    (a₂ := descentVal (B := B) e P₂)
    (descentSqrt_ne_zero (B := B) hderiv_ne P₁)
    (descentSqrt_ne_zero (B := B) hderiv_ne P₂)
    (descentSqrt_sq (B := B) e P₁)
    (descentSqrt_sq (B := B) e P₂) hsame
  obtain ⟨c₂, hc₂, hrel₂⟩ := descentVal_mul_sq (B := B) he hderiv_ne P₁ (-P₂)
  rw [← sub_eq_add_neg, descentVal_neg] at hrel₂
  have hv₂_ne : descentVal (B := B) e P₂ ≠ 0 := fun h0 =>
    descentValC_ne_zero (B := B) hderiv_ne P₂ (congrArg Subtype.val h0)
  refine ⟨c₂ / (c₁ * descentVal (B := B) e P₂),
    div_ne_zero hc₂ (mul_ne_zero hc₁ hv₂_ne), ?_⟩
  rw [hrel₁] at hrel₂
  field_simp
  linear_combination hrel₂

private lemma monic_irreducible_isCoprime_of_aeval_ne_zero
    {g₁ g₂ : ℚ[X]} {z : ℂ} (hg₁_mon : g₁.Monic) (hg₁_irr : Irreducible g₁)
    (hg₂_mon : g₂.Monic) (hg₂_irr : Irreducible g₂)
    (hz₂ : Polynomial.aeval z g₂ = 0) (hz₁ : Polynomial.aeval z g₁ ≠ 0) :
    IsCoprime g₁ g₂ := by
  rw [hg₁_irr.coprime_iff_not_dvd]
  rintro ⟨q, hq⟩
  have hu : IsUnit q := by
    rcases hg₂_irr.isUnit_or_isUnit hq with h1 | h2
    · exact absurd h1 hg₁_irr.not_isUnit
    · exact h2
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
  have hc1 : c = 1 := by
    have hlc : g₂.leadingCoeff = g₁.leadingCoeff * q.leadingCoeff := by
      rw [hq, leadingCoeff_mul]
    rw [hg₂_mon.leadingCoeff, hg₁_mon.leadingCoeff, one_mul, ← hc, leadingCoeff_C] at hlc
    exact hlc.symm
  have heq : g₂ = g₁ := by rw [hq, ← hc, hc1, C_1, mul_one]
  rw [heq] at hz₂
  exact hz₁ hz₂

private lemma descentKernel_halve_or_twoTorsion {A B : ℤ} {e : Fin 3 → ℂ}
    (_hfac : ∀ z : ℂ, z ^ 3 + (A : ℂ) * z + (B : ℂ) = (z - e 0) * (z - e 1) * (z - e 2))
    (hroots : ∀ i : Fin 3, (e i) ^ 3 + (A : ℂ) * (e i) + (B : ℂ) = 0)
    (hpw : Pairwise (fun i j : Fin 3 => e i ≠ e j))
    (R : (shortWeierstrass A B).toAffine.Point)
    (hker : ∀ i : Fin 3, ∃ c : IntermediateField.adjoin ℚ ({e i} : Set ℂ),
      descentVal (B := B) (e i) R = c ^ 2) :
    (2 : ℕ) • R = 0 ∨ R ∈ SingleFold.AbstractRank.doubleRange (shortWeierstrass A B).toAffine.Point := by
  rcases R with _ | ⟨x₀, y₀, hR⟩
  · exact Or.inl (nsmul_zero 2)
  by_cases hy₀ : y₀ = 0
  · left
    rw [two_nsmul]
    refine Affine.Point.add_of_Y_eq rfl ?_
    simp [Affine.negY, shortWeierstrass, hy₀]
  · right
    have hcurve₀ : y₀ ^ 2 = x₀ ^ 3 + (A : ℚ) * x₀ + (B : ℚ) := shortWeierstrass_point_eq hR
    have hx₀_ne : ∀ i : Fin 3, (x₀ : ℂ) ≠ e i := by
      intro i hxe
      have hyC : (y₀ : ℂ) ^ 2 = 0 := by
        have hC : (y₀ : ℂ) ^ 2 = (x₀ : ℂ) ^ 3 + (A : ℂ) * (x₀ : ℂ) + (B : ℂ) := by
          exact_mod_cast hcurve₀
        rw [hC, hxe, hroots i]
      exact hy₀ (by exact_mod_cast sq_eq_zero_iff.mp hyC)
    have hg_int : ∀ i : Fin 3, IsIntegral ℚ (e i) := fun i => by
      refine ⟨X ^ 3 + C (A : ℚ) * X + C (B : ℚ),
        (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.1, ?_⟩
      simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C, eq_ratCast, Rat.cast_intCast]
      exact hroots i
    have hP_poly : ∀ i : Fin 3, ∃ P : ℚ[X],
        (Polynomial.aeval (e i) P) ^ 2 = (x₀ : ℂ) - e i := by
      intro i
      obtain ⟨c, hc⟩ := hker i
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hg_int i).isAlgebraic
      have hc_mem : (c : ℂ) ∈ (IntermediateField.adjoin ℚ ({e i} : Set ℂ)).toSubalgebra := c.2
      rw [hsub, Algebra.adjoin_singleton_eq_range_aeval] at hc_mem
      obtain ⟨P, hP⟩ := hc_mem
      change Polynomial.aeval (e i) P = (c : ℂ) at hP
      refine ⟨P, ?_⟩
      rw [hP]
      have hvalC : (descentVal (B := B) (e i) (.some x₀ y₀ hR) : ℂ) = (c : ℂ) ^ 2 := by
        exact_mod_cast congrArg Subtype.val hc
      have hdesc : (descentVal (B := B) (e i) (.some x₀ y₀ hR) : ℂ) = (x₀ : ℂ) - e i := by
        change descentValC (B := B) A (e i) (.some x₀ y₀ hR) = _
        simp [descentValC, hx₀_ne i]
      rw [← hvalC, hdesc]
    choose P hP using hP_poly
    let g : Fin 3 → ℚ[X] := fun i => minpoly ℚ (e i)
    have hg_mon : ∀ i : Fin 3, (g i).Monic := fun i => minpoly.monic (hg_int i)
    have hg_irr : ∀ i : Fin 3, Irreducible (g i) := fun i => minpoly.irreducible (hg_int i)
    have hg_aeval : ∀ i : Fin 3, Polynomial.aeval (e i) (g i) = 0 :=
      fun i => minpoly.aeval ℚ (e i)
    have hg_transfer : ∀ i j : Fin 3,
        Polynomial.aeval (e j) (g i) = 0 → (Polynomial.aeval (e j) (P i)) ^ 2 = (x₀ : ℂ) - e j := by
      intro i j hij
      have hdvd : g i ∣ (P i) ^ 2 - (C x₀ - X) := by
        apply minpoly.dvd ℚ (e i)
        simp [map_sub, map_pow, aeval_C, aeval_X, hP i]
      obtain ⟨q, hq⟩ := hdvd
      have h0 : Polynomial.aeval (e j) ((P i) ^ 2 - (C x₀ - X)) = 0 := by
        rw [hq, map_mul, hij, zero_mul]
      simp only [map_sub, map_pow, aeval_C, aeval_X] at h0
      exact sub_eq_zero.mp h0
    have hex_W₀ : ∃ W₀ : ℚ[X], ∀ i : Fin 3,
        (Polynomial.aeval (e i) W₀) ^ 2 = (x₀ : ℂ) - e i := by
      by_cases h01 : Polynomial.aeval (e 1) (g 0) = 0
      · by_cases h02 : Polynomial.aeval (e 2) (g 0) = 0
        · refine ⟨P 0, fun i => ?_⟩
          fin_cases i
          · exact hP 0
          · exact hg_transfer 0 1 h01
          · exact hg_transfer 0 2 h02
        · obtain ⟨U, V, hUV⟩ := monic_irreducible_isCoprime_of_aeval_ne_zero
            (hg_mon 0) (hg_irr 0) (hg_mon 2) (hg_irr 2) (hg_aeval 2) h02
          refine ⟨P 2 * U * g 0 + P 0 * V * g 2, fun i => ?_⟩
          have hUV_eval : ∀ z : ℂ,
              Polynomial.aeval z U * Polynomial.aeval z (g 0) +
                Polynomial.aeval z V * Polynomial.aeval z (g 2) = 1 := fun z => by
            simpa [map_add, map_mul] using congrArg (Polynomial.aeval z) hUV
          fin_cases i
          · have h1 := hUV_eval (e 0)
            rw [hg_aeval 0, mul_zero, zero_add] at h1
            simp only [Fin.zero_eta, map_add, map_mul, hg_aeval 0, mul_zero, zero_add,
              mul_assoc, h1, mul_one]
            exact hP 0
          · have h1 := hUV_eval (e 1)
            rw [h01, mul_zero, zero_add] at h1
            simp only [Fin.mk_one, map_add, map_mul, h01, mul_zero, zero_add,
              mul_assoc, h1, mul_one]
            exact hg_transfer 0 1 h01
          · have h1 := hUV_eval (e 2)
            rw [hg_aeval 2, mul_zero, add_zero] at h1
            simp only [Fin.reduceFinMk, map_add, map_mul, hg_aeval 2, mul_zero, add_zero,
              mul_assoc, h1, mul_one]
            exact hP 2
      · by_cases h02 : Polynomial.aeval (e 2) (g 0) = 0
        · obtain ⟨U, V, hUV⟩ := monic_irreducible_isCoprime_of_aeval_ne_zero
            (hg_mon 0) (hg_irr 0) (hg_mon 1) (hg_irr 1) (hg_aeval 1) h01
          refine ⟨P 1 * U * g 0 + P 0 * V * g 1, fun i => ?_⟩
          have hUV_eval : ∀ z : ℂ,
              Polynomial.aeval z U * Polynomial.aeval z (g 0) +
                Polynomial.aeval z V * Polynomial.aeval z (g 1) = 1 := fun z => by
            simpa [map_add, map_mul] using congrArg (Polynomial.aeval z) hUV
          fin_cases i
          · have h1 := hUV_eval (e 0)
            rw [hg_aeval 0, mul_zero, zero_add] at h1
            simp only [Fin.zero_eta, map_add, map_mul, hg_aeval 0, mul_zero, zero_add,
              mul_assoc, h1, mul_one]
            exact hP 0
          · have h1 := hUV_eval (e 1)
            rw [hg_aeval 1, mul_zero, add_zero] at h1
            simp only [Fin.mk_one, map_add, map_mul, hg_aeval 1, mul_zero, add_zero,
              mul_assoc, h1, mul_one]
            exact hP 1
          · have h1 := hUV_eval (e 2)
            rw [h02, mul_zero, zero_add] at h1
            simp only [Fin.reduceFinMk, map_add, map_mul, h02, mul_zero, zero_add,
              mul_assoc, h1, mul_one]
            exact hg_transfer 0 2 h02
        · obtain ⟨U₁, V₁, hUV₁⟩ := monic_irreducible_isCoprime_of_aeval_ne_zero
            (hg_mon 0) (hg_irr 0) (hg_mon 1) (hg_irr 1) (hg_aeval 1) h01
          let W₀₁ : ℚ[X] := P 1 * U₁ * g 0 + P 0 * V₁ * g 1
          have hW₀₁_0 : (Polynomial.aeval (e 0) W₀₁) ^ 2 = (x₀ : ℂ) - e 0 := by
            have h1 : Polynomial.aeval (e 0) U₁ * Polynomial.aeval (e 0) (g 0) +
                Polynomial.aeval (e 0) V₁ * Polynomial.aeval (e 0) (g 1) = 1 := by
              simpa [map_add, map_mul] using congrArg (Polynomial.aeval (e 0)) hUV₁
            rw [hg_aeval 0, mul_zero, zero_add] at h1
            dsimp only [W₀₁]
            simp only [map_add, map_mul, hg_aeval 0, mul_zero, zero_add, mul_assoc, h1, mul_one]
            exact hP 0
          have hW₀₁_1 : (Polynomial.aeval (e 1) W₀₁) ^ 2 = (x₀ : ℂ) - e 1 := by
            have h1 : Polynomial.aeval (e 1) U₁ * Polynomial.aeval (e 1) (g 0) +
                Polynomial.aeval (e 1) V₁ * Polynomial.aeval (e 1) (g 1) = 1 := by
              simpa [map_add, map_mul] using congrArg (Polynomial.aeval (e 1)) hUV₁
            rw [hg_aeval 1, mul_zero, add_zero] at h1
            dsimp only [W₀₁]
            simp only [map_add, map_mul, hg_aeval 1, mul_zero, add_zero, mul_assoc, h1, mul_one]
            exact hP 1
          by_cases h12 : Polynomial.aeval (e 2) (g 1) = 0
          · refine ⟨W₀₁, fun i => ?_⟩
            fin_cases i
            · exact hW₀₁_0
            · exact hW₀₁_1
            · have h1 : Polynomial.aeval (e 2) U₁ * Polynomial.aeval (e 2) (g 0) +
                  Polynomial.aeval (e 2) V₁ * Polynomial.aeval (e 2) (g 1) = 1 := by
                simpa [map_add, map_mul] using congrArg (Polynomial.aeval (e 2)) hUV₁
              rw [h12, mul_zero, add_zero] at h1
              dsimp only [W₀₁]
              simp only [Fin.reduceFinMk, map_add, map_mul, h12, mul_zero, add_zero,
                mul_assoc, h1, mul_one]
              exact hg_transfer 1 2 h12
          · have hcop02 := monic_irreducible_isCoprime_of_aeval_ne_zero
              (hg_mon 0) (hg_irr 0) (hg_mon 2) (hg_irr 2) (hg_aeval 2) h02
            have hcop12 := monic_irreducible_isCoprime_of_aeval_ne_zero
              (hg_mon 1) (hg_irr 1) (hg_mon 2) (hg_irr 2) (hg_aeval 2) h12
            obtain ⟨U₂, V₂, hUV₂⟩ := hcop02.mul_left hcop12
            refine ⟨P 2 * U₂ * (g 0 * g 1) + W₀₁ * V₂ * g 2, fun i => ?_⟩
            have hUV₂_eval : ∀ z : ℂ,
                Polynomial.aeval z U₂ * (Polynomial.aeval z (g 0) * Polynomial.aeval z (g 1)) +
                  Polynomial.aeval z V₂ * Polynomial.aeval z (g 2) = 1 := fun z => by
              simpa [map_add, map_mul] using congrArg (Polynomial.aeval z) hUV₂
            fin_cases i
            · have h1 := hUV₂_eval (e 0)
              rw [hg_aeval 0, zero_mul, mul_zero, zero_add] at h1
              simp only [Fin.zero_eta, map_add, map_mul, hg_aeval 0, zero_mul, mul_zero,
                zero_add, mul_assoc, h1, mul_one]
              exact hW₀₁_0
            · have h1 := hUV₂_eval (e 1)
              rw [hg_aeval 1, mul_zero, mul_zero, zero_add] at h1
              simp only [Fin.mk_one, map_add, map_mul, hg_aeval 1, mul_zero,
                zero_add, mul_assoc, h1, mul_one]
              exact hW₀₁_1
            · have h1 := hUV₂_eval (e 2)
              rw [hg_aeval 2, mul_zero, add_zero] at h1
              simp only [Fin.reduceFinMk, map_add, map_mul, hg_aeval 2, mul_zero, add_zero]
              have hsimp : Polynomial.aeval (e 2) (P 2) * Polynomial.aeval (e 2) U₂ *
                  (Polynomial.aeval (e 2) (g 0) * Polynomial.aeval (e 2) (g 1)) =
                  Polynomial.aeval (e 2) (P 2) := by
                rw [mul_assoc (Polynomial.aeval (e 2) (P 2)), h1, mul_one]
              rw [hsimp]
              exact hP 2
    obtain ⟨W₀, hW₀⟩ := hex_W₀
    let F_rat : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
    have hF_mon : F_rat.Monic := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.1
    have hF_deg : F_rat.natDegree = 3 := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.2
    let w : ℚ[X] := W₀ %ₘ F_rat
    let a₀ : ℚ := w.coeff 0
    let a₁ : ℚ := w.coeff 1
    let a₂ : ℚ := w.coeff 2
    have hw_eq : w = C a₀ + C a₁ * X + C a₂ * X ^ 2 := by
      have hlt : w.natDegree < 3 ∨ w = 0 := by
        by_cases hw0 : w = 0
        · exact Or.inr hw0
        · left
          have hdeg_lt := Polynomial.degree_modByMonic_lt W₀ hF_mon
          have hw_deg : w.degree = (w.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hw0
          have hF_deg' : F_rat.degree = (3 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hF_mon.ne_zero, hF_deg]; rfl
          change w.degree < F_rat.degree at hdeg_lt
          rw [hw_deg, hF_deg'] at hdeg_lt
          exact WithBot.coe_lt_coe.mp hdeg_lt
      ext n
      rcases n with _ | _ | _ | n'
      · simp [a₀]
      · simp [a₁]
      · simp [a₂]
      · have h_rhs : (C a₀ + C a₁ * X + C a₂ * X ^ 2).coeff (n' + 3) = 0 := by
          have hd : (C a₀ + C a₁ * X + C a₂ * X ^ 2).natDegree ≤ 2 := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
              · rw [natDegree_C]; exact Nat.zero_le 2
              · exact (natDegree_C_mul_le _ _).trans (by simp)
            · exact (natDegree_C_mul_le _ _).trans (by simp)
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h_rhs]
        rcases hlt with hdeg3 | hw0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · simp [hw0]
    have hw_eval : ∀ i : Fin 3,
        ((a₀ : ℂ) + (a₁ : ℂ) * e i + (a₂ : ℂ) * (e i) ^ 2) ^ 2 = (x₀ : ℂ) - e i := by
      intro i
      have hdiv := Polynomial.modByMonic_add_div W₀ F_rat
      have hFe : Polynomial.aeval (e i) F_rat = 0 := by
        simpa [F_rat, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C] using hroots i
      have hwe : Polynomial.aeval (e i) w = Polynomial.aeval (e i) W₀ := by
        have := congrArg (Polynomial.aeval (e i)) hdiv
        dsimp only [w]
        simpa [map_add, map_mul, hFe] using this
      have hwe_val : Polynomial.aeval (e i) w =
          (a₀ : ℂ) + (a₁ : ℂ) * e i + (a₂ : ℂ) * (e i) ^ 2 := by
        rw [hw_eq]
        simp [map_add, map_mul, map_pow, aeval_C, aeval_X]
      rw [← hwe_val, hwe]
      exact hW₀ i
    let c₂ : ℚ := a₁ ^ 2 + 2 * a₀ * a₂ - (A : ℚ) * a₂ ^ 2
    let c₁ : ℚ := 2 * a₀ * a₁ + 1 - (2 * (A : ℚ) * a₁ * a₂ + (B : ℚ) * a₂ ^ 2)
    let c₀ : ℚ := a₀ ^ 2 - x₀ - 2 * (B : ℚ) * a₁ * a₂
    have hquad_zero : ∀ i : Fin 3,
        (c₂ : ℂ) * (e i) ^ 2 + (c₁ : ℂ) * e i + (c₀ : ℂ) = 0 := by
      intro i
      dsimp only [c₂, c₁, c₀]
      push_cast
      linear_combination hw_eval i - ((a₂ : ℂ) ^ 2 * e i + 2 * (a₁ : ℂ) * (a₂ : ℂ)) * hroots i
    have hc₂_0 : c₂ = 0 := by
      have h01_ne : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr (hpw (by decide : (0 : Fin 3) ≠ 1))
      have h12_ne : e 1 - e 2 ≠ 0 := sub_ne_zero.mpr (hpw (by decide : (1 : Fin 3) ≠ 2))
      have h02_ne : e 0 - e 2 ≠ 0 := sub_ne_zero.mpr (hpw (by decide : (0 : Fin 3) ≠ 2))
      have hd01 : (e 0 - e 1) * ((c₂ : ℂ) * (e 0 + e 1) + (c₁ : ℂ)) = 0 := by
        linear_combination hquad_zero 0 - hquad_zero 1
      have hl01 : (c₂ : ℂ) * (e 0 + e 1) + (c₁ : ℂ) = 0 :=
        (mul_eq_zero.mp hd01).resolve_left h01_ne
      have hd12 : (e 1 - e 2) * ((c₂ : ℂ) * (e 1 + e 2) + (c₁ : ℂ)) = 0 := by
        linear_combination hquad_zero 1 - hquad_zero 2
      have hl12 : (c₂ : ℂ) * (e 1 + e 2) + (c₁ : ℂ) = 0 :=
        (mul_eq_zero.mp hd12).resolve_left h12_ne
      have hd02 : (e 0 - e 2) * (c₂ : ℂ) = 0 := by linear_combination hl01 - hl12
      exact_mod_cast (mul_eq_zero.mp hd02).resolve_left h02_ne
    have hc₁_0 : c₁ = 0 := by
      have h01_ne : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr (hpw (by decide : (0 : Fin 3) ≠ 1))
      have hd01 : (e 0 - e 1) * ((c₂ : ℂ) * (e 0 + e 1) + (c₁ : ℂ)) = 0 := by
        linear_combination hquad_zero 0 - hquad_zero 1
      have hl01 : (c₂ : ℂ) * (e 0 + e 1) + (c₁ : ℂ) = 0 :=
        (mul_eq_zero.mp hd01).resolve_left h01_ne
      rw [hc₂_0, Rat.cast_zero, zero_mul, zero_add] at hl01
      exact_mod_cast hl01
    have hc₀_0 : c₀ = 0 := by
      have h0 := hquad_zero 0
      simp only [hc₂_0, hc₁_0, Rat.cast_zero, zero_mul, zero_add] at h0
      exact_mod_cast h0
    have ha₂_ne : a₂ ≠ 0 := by
      intro ha₂
      have ha₁_sq : a₁ ^ 2 = 0 := by
        dsimp only [c₂] at hc₂_0; rw [ha₂] at hc₂_0; linarith
      have ha₁ : a₁ = 0 := sq_eq_zero_iff.mp ha₁_sq
      dsimp only [c₁] at hc₁_0
      rw [ha₁, ha₂] at hc₁_0
      norm_num at hc₁_0
    let x_Q : ℚ := a₁ / a₂
    let y_Q : ℚ := 1 / a₂
    have hy_Q_ne : y_Q ≠ 0 := one_div_ne_zero ha₂_ne
    have hQ_eq : y_Q ^ 2 = x_Q ^ 3 + (A : ℚ) * x_Q + (B : ℚ) := by
      dsimp only [x_Q, y_Q]
      field_simp
      dsimp only [c₂, c₁] at hc₂_0 hc₁_0
      linear_combination a₂ * hc₁_0 - a₁ * hc₂_0
    have hQ_ns : (shortWeierstrass A B).toAffine.Nonsingular x_Q y_Q := by
      rw [Affine.Nonsingular, Affine.equation_iff]
      refine ⟨by dsimp only [shortWeierstrass]; linarith, Or.inr ?_⟩
      rw [Affine.evalEval_polynomialY]
      dsimp only [shortWeierstrass]
      intro h0
      apply hy_Q_ne
      linarith
    let Q : (shortWeierstrass A B).toAffine.Point := .some x_Q y_Q hQ_ns
    have hy_Q_neg : y_Q ≠ (shortWeierstrass A B).toAffine.negY x_Q y_Q := by
      simp only [Affine.negY, shortWeierstrass]
      intro h; apply hy_Q_ne; linarith
    have h2Q_eq : (2 : ℕ) • Q =
        .some
          ((shortWeierstrass A B).toAffine.addX x_Q x_Q
            ((shortWeierstrass A B).toAffine.slope x_Q x_Q y_Q y_Q))
          ((shortWeierstrass A B).toAffine.addY x_Q x_Q y_Q
            ((shortWeierstrass A B).toAffine.slope x_Q x_Q y_Q y_Q))
          ((shortWeierstrass A B).toAffine.nonsingular_add hQ_ns hQ_ns
            (fun h => hy_Q_neg h.2)) := by
      dsimp only [Q]
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_ne hy_Q_neg
    let x₂ : ℚ := (shortWeierstrass A B).toAffine.addX x_Q x_Q
      ((shortWeierstrass A B).toAffine.slope x_Q x_Q y_Q y_Q)
    let y₂ : ℚ := (shortWeierstrass A B).toAffine.addY x_Q x_Q y_Q
      ((shortWeierstrass A B).toAffine.slope x_Q x_Q y_Q y_Q)
    have hx₂_eq_x₀ : x₂ = x₀ := by
      have hℓQ : (shortWeierstrass A B).toAffine.slope x_Q x_Q y_Q y_Q =
          (3 * a₁ ^ 2 + (A : ℚ) * a₂ ^ 2) / (2 * a₂) := by
        rw [Affine.slope_of_Y_ne rfl hy_Q_neg]
        simp only [Affine.negY, shortWeierstrass]
        dsimp only [x_Q, y_Q]
        have h2_ne : (2 : ℚ) ≠ 0 := two_ne_zero
        field_simp
        ring
      have hx₂_val : x₂ = ((3 * a₁ ^ 2 + (A : ℚ) * a₂ ^ 2) ^ 2 - 8 * a₁ * a₂) / (4 * a₂ ^ 2) := by
        dsimp only [x₂]
        rw [hℓQ]
        simp only [Affine.addX, shortWeierstrass]
        dsimp only [x_Q]
        have h2_ne : (2 : ℚ) ≠ 0 := two_ne_zero
        field_simp
        ring
      rw [hx₂_val, div_eq_iff (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 ha₂_ne))]
      dsimp only [c₂, c₁, c₀] at hc₂_0 hc₁_0 hc₀_0
      linear_combination
        4 * a₂ ^ 2 * hc₀_0 - 8 * a₁ * a₂ * hc₁_0 +
          (9 * a₁ ^ 2 - 2 * a₀ * a₂ - (A : ℚ) * a₂ ^ 2) * hc₂_0
    have hy₂_sq : y₂ ^ 2 = y₀ ^ 2 := by
      have hns₂ := (shortWeierstrass A B).toAffine.nonsingular_add hQ_ns hQ_ns
        (fun h => hy_Q_neg h.2)
      have hcurve₂ := shortWeierstrass_point_eq hns₂
      change y₂ ^ 2 = x₂ ^ 3 + (A : ℚ) * x₂ + (B : ℚ) at hcurve₂
      rw [hcurve₂, hx₂_eq_x₀, ← hcurve₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₂_sq with hy_same | hy_opp
    · refine ⟨Q, ?_⟩
      change (2 : ℕ) • Q = .some x₀ y₀ hR
      rw [h2Q_eq]
      change Affine.Point.some x₂ y₂ _ = Affine.Point.some x₀ y₀ hR
      rw [Affine.Point.some.injEq]
      exact ⟨hx₂_eq_x₀, hy_same⟩
    · refine ⟨-Q, ?_⟩
      change (2 : ℕ) • (-Q) = .some x₀ y₀ hR
      have hneg2 : (2 : ℕ) • (-Q) = -((2 : ℕ) • Q) := by rw [two_nsmul, two_nsmul]; abel
      rw [hneg2, h2Q_eq, Affine.Point.neg_some]
      change Affine.Point.some x₂ ((shortWeierstrass A B).toAffine.negY x₂ y₂) _ =
        Affine.Point.some x₀ y₀ hR
      rw [Affine.Point.some.injEq]
      refine ⟨hx₂_eq_x₀, ?_⟩
      simp only [Affine.negY, shortWeierstrass]
      linarith

private lemma shortWeierstrass_exists_twoTorsion_finset (A B : ℤ) :
    ∃ T₂ : Finset (shortWeierstrass A B).toAffine.Point,
      T₂.card ≤ 4 ∧
      ∀ R : (shortWeierstrass A B).toAffine.Point, (2 : ℕ) • R = 0 → R ∈ T₂ := by
  classical
  let P_Q : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
  have hPQ_mon : P_Q.Monic := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.1
  have hPQ_deg : P_Q.natDegree = 3 := (cubic_degree_and_monic ℚ (A : ℚ) (B : ℚ)).2.2
  let R_fin : Finset ℚ := P_Q.roots.toFinset
  have hR_card : R_fin.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_Q).trans (by rw [hPQ_deg]))
  let mkPt : ℚ → (shortWeierstrass A B).toAffine.Point := fun x =>
    if h : (shortWeierstrass A B).toAffine.Nonsingular x 0 then .some x 0 h else 0
  let T₂ : Finset (shortWeierstrass A B).toAffine.Point := insert 0 (R_fin.image mkPt)
  refine ⟨T₂, ?_, ?_⟩
  · calc T₂.card ≤ (R_fin.image mkPt).card + 1 := Finset.card_insert_le _ _
      _ ≤ R_fin.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 4 := by omega
  · rintro (_ | ⟨x, y, hxy⟩) h2R
    · exact Finset.mem_insert_self 0 _
    · have hy0 : y = 0 := by
        by_contra hy_ne
        have hy_neg : y ≠ (shortWeierstrass A B).toAffine.negY x y := by
          simp only [Affine.negY, shortWeierstrass]
          intro h; apply hy_ne; linarith
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy_neg] at h2R
        exact Affine.Point.some_ne_zero _ h2R
      subst hy0
      have hx_root : x ∈ R_fin := by
        rw [Multiset.mem_toFinset, mem_roots hPQ_mon.ne_zero, IsRoot.def]
        have hcurve := shortWeierstrass_point_eq hxy
        dsimp only [P_Q]
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
        linarith
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx_root, ?_⟩)
      dsimp only [mkPt]
      simp only [hxy, ↓reduceDIte]

private lemma shortWeierstrass_exists_cover_card_le
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0), IsScalingMinimal A B →
        letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
        ∃ F : Finset (shortWeierstrass A B).toAffine.Point,
          (∀ P : (shortWeierstrass A B).toAffine.Point, ∃ R ∈ F, ∃ Q, P = R + (2 : ℕ) • Q) ∧
          (F.card : ℝ) ≤ C₀ * (ellipticConductorRadical (shortWeierstrass A B) : ℝ) ^ ε := by
  classical
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨C_nf, hC_nf_pos, hC_nf⟩ :=
    card_subfields_unramified_outside_le_rpow 6 (by decide) hε3
  let C₀ : ℝ := 4 * C_nf ^ 3 * (6 : ℝ) ^ ε
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun A B hΔ hmin => ?_⟩
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  let N_rad : ℕ := ellipticConductorRadical (shortWeierstrass A B)
  have hN_pos : 1 ≤ N_rad := ellipticConductorRadical_pos (shortWeierstrass A B)
  let m : ℕ := 6 * N_rad
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨hS_fin, hS_card⟩ := hC_nf ℂ m hm_pos
  let S_fin : Finset (IntermediateField ℚ ℂ) := hS_fin.toFinset
  obtain ⟨e, hfac, hroots, hpw, hderiv_ne, hcofac⟩ := exists_three_cubic_roots A B hΔ
  let TripleFin : Finset (Fin 3 → IntermediateField ℚ ℂ) := Fintype.piFinset fun _ => S_fin
  let Φ : (shortWeierstrass A B).toAffine.Point → (Fin 3 → IntermediateField ℚ ℂ) :=
    fun P i => descentField (B := B) (e i) P
  have hΦ_mem : ∀ P : (shortWeierstrass A B).toAffine.Point, Φ P ∈ TripleFin := by
    intro P
    rw [Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact descentField_finrank_and_unramified hΔ hmin (hroots i) (hderiv_ne i) (hcofac i) P
  obtain ⟨T₂, hT₂_card, hT₂_mem⟩ := shortWeierstrass_exists_twoTorsion_finset A B
  let rep : (Fin 3 → IntermediateField ℚ ℂ) → (shortWeierstrass A B).toAffine.Point :=
    fun L => if h : ∃ P, Φ P = L then h.choose else 0
  let F : Finset (shortWeierstrass A B).toAffine.Point :=
    (TripleFin ×ˢ T₂).image fun p => rep p.1 + p.2
  refine ⟨F, ?_, ?_⟩
  · intro P
    have hex : ∃ P', Φ P' = Φ P := ⟨P, rfl⟩
    let P₀ := rep (Φ P)
    have hΦ_eq : Φ P₀ = Φ P := by
      dsimp only [P₀, rep]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec
    have hker : ∀ i : Fin 3, ∃ c : IntermediateField.adjoin ℚ ({e i} : Set ℂ),
        descentVal (B := B) (e i) (P - P₀) = c ^ 2 := by
      intro i
      obtain ⟨c, _, hc⟩ := descentVal_sub_is_sq_of_same_field (B := B) (hroots i) (hderiv_ne i)
        (congrFun hΦ_eq.symm i)
      exact ⟨c, hc⟩
    rcases descentKernel_halve_or_twoTorsion hfac hroots hpw (P - P₀) hker with h2t | ⟨Q, hQ⟩
    · refine ⟨P₀ + (P - P₀), ?_, 0, by simp⟩
      refine Finset.mem_image.mpr ⟨(Φ P, P - P₀), Finset.mem_product.mpr ⟨hΦ_mem P, hT₂_mem _ h2t⟩, rfl⟩
    · refine ⟨P₀ + 0, ?_, Q, ?_⟩
      · refine Finset.mem_image.mpr ⟨(Φ P, 0), Finset.mem_product.mpr ⟨hΦ_mem P, hT₂_mem 0 (by simp)⟩, rfl⟩
      · simp only [nsmulAddMonoidHom_apply] at hQ
        rw [add_zero, hQ]
        abel
  · have hcard_nat : F.card ≤ S_fin.card ^ 3 * 4 := by
      calc F.card ≤ (TripleFin ×ˢ T₂).card := Finset.card_image_le
        _ = TripleFin.card * T₂.card := Finset.card_product _ _
        _ ≤ TripleFin.card * 4 := Nat.mul_le_mul_left _ hT₂_card
        _ = S_fin.card ^ 3 * 4 := by
            rw [Fintype.card_piFinset_const]
    have hS_eq : (S_fin.card : ℝ) = ((Set.Finite.toFinset hS_fin).card : ℝ) := rfl
    have hncard : (S_fin.card : ℝ) ≤ C_nf * (m : ℝ) ^ (ε / 3) := by
      have h1 : S_fin.card = {K : IntermediateField ℚ ℂ |
          ∃ (_ : FiniteDimensional ℚ K),
            Module.finrank ℚ K ≤ 6 ∧
            ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}.ncard := by
        rw [Set.ncard_eq_toFinset_card _ hS_fin]
      rw [h1]
      exact hS_card
    have hm_rpow : ((m : ℝ) ^ (ε / 3)) ^ 3 = (6 : ℝ) ^ ε * (N_rad : ℝ) ^ ε := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [← Real.rpow_natCast ((m : ℝ) ^ (ε / 3)) 3, ← Real.rpow_mul hm_nn]
      have h3 : ε / 3 * (3 : ℕ) = ε := by push_cast; ring
      rw [h3]
      dsimp only [m]
      push_cast
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N_rad)]
    calc (F.card : ℝ)
        ≤ ((S_fin.card ^ 3 * 4 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = 4 * (S_fin.card : ℝ) ^ 3 := by push_cast; ring
      _ ≤ 4 * (C_nf * (m : ℝ) ^ (ε / 3)) ^ 3 := by
          gcongr
      _ = 4 * C_nf ^ 3 * ((m : ℝ) ^ (ε / 3)) ^ 3 := by ring
      _ = C₀ * (N_rad : ℝ) ^ ε := by rw [hm_rpow]; dsimp only [C₀]; ring

/-! ## Section 3: Unconditional Mordell–Weil Theorem & Elliptic Curve Rank Growth Conjecture -/

/-- Néron–Tate canonical height on the Mordell–Weil group `W.toAffine.Point` of an elliptic curve
`W : WeierstrassCurve ℚ`, defined via Tate's limit `lim_{n → ∞} 4^{-n} h((2^n) • P)`. -/
def ellipticCanonicalHeight (W : WeierstrassCurve ℚ) : W.toAffine.Point → ℝ :=
  SingleFold.QuadraticLimit.limit WeierstrassCurve.Affine.Point.naiveHeight

lemma ellipticCanonicalHeight_properties (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (∃ C : ℝ, ∀ P : W.toAffine.Point, |P.naiveHeight - ellipticCanonicalHeight W P| ≤ C) ∧
    ellipticCanonicalHeight W 0 = 0 ∧
    (∀ P : W.toAffine.Point, 0 ≤ ellipticCanonicalHeight W P) ∧
    (∀ P Q : W.toAffine.Point,
      ellipticCanonicalHeight W (P + Q) + ellipticCanonicalHeight W (P - Q) =
        2 * ellipticCanonicalHeight W P + 2 * ellipticCanonicalHeight W Q) ∧
    (∀ (P : W.toAffine.Point) (n : ℕ),
      ellipticCanonicalHeight W (n • P) = (n : ℝ) ^ 2 * ellipticCanonicalHeight W P) := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have h0 : WeierstrassCurve.Affine.Point.naiveHeight (0 : W.toAffine.Point) = 0 :=
    SingleFold.CurveHeight.naiveHeight_zero
  have hnn : ∀ P : W.toAffine.Point, 0 ≤ P.naiveHeight := fun P => by
    rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
    exact Height.logHeight_nonneg _
  refine ⟨⟨C / 3, SingleFold.QuadraticLimit.error_bound _ C h0 hC⟩,
    SingleFold.QuadraticLimit.limit_zero _ C h0 hC,
    SingleFold.QuadraticLimit.limit_nonneg _ C h0 hC hnn,
    fun P Q => ?_,
    SingleFold.QuadraticLimit.limit_nsmul _ C h0 hC⟩
  have hp := SingleFold.QuadraticLimit.limit_parallelogram
    WeierstrassCurve.Affine.Point.naiveHeight C h0 hC P Q
  unfold ellipticCanonicalHeight
  linarith

noncomputable instance instNorthcottEllipticCanonicalHeight
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Northcott (ellipticCanonicalHeight W) where
  finite_le B := by
    obtain ⟨⟨C, hC⟩, _, _, _, _⟩ := ellipticCanonicalHeight_properties W
    refine (Northcott.finite_le
      (h := (WeierstrassCurve.Affine.Point.naiveHeight : W.toAffine.Point → ℝ)) (B + C)).subset ?_
    intro P hP
    change ellipticCanonicalHeight W P ≤ B at hP
    have herr := (abs_le.mp (hC P)).2
    change P.naiveHeight ≤ B + C
    linarith

private instance instFiniteEllipticDoubleKernel (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Finite (SingleFold.AbstractRank.doubleKernel W.toAffine.Point) := by
  obtain ⟨_, h0, _, _, hnsmul⟩ := ellipticCanonicalHeight_properties W
  let S : Set W.toAffine.Point := {P | ellipticCanonicalHeight W P ≤ 0}
  have hS : S.Finite := Northcott.finite_le (h := ellipticCanonicalHeight W) 0
  let f : SingleFold.AbstractRank.doubleKernel W.toAffine.Point → S := fun P => ⟨P.val, by
    have hh := hnsmul P.val 2
    have hp : (2 : ℕ) • P.val = 0 := P.property
    rw [hp, h0] at hh
    norm_num at hh
    change ellipticCanonicalHeight W P.val ≤ 0
    linarith⟩
  haveI : Finite S := hS.to_subtype
  refine Finite.of_injective f fun x y h => ?_
  have h1 : (f x).1 = (f y).1 := congrArg Subtype.val h
  exact Subtype.ext h1

private lemma pow_two_finrank_le_doubleRange_index (A : Type) [AddCommGroup A] [AddGroup.FG A]
    [Finite (SingleFold.AbstractRank.doubleKernel A)] :
    2 ^ Module.finrank ℤ A ≤ (SingleFold.AbstractRank.doubleRange A).index := by
  classical
  obtain ⟨n, ι, hi, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let T := DirectSum ι (fun i => ZMod (p i ^ e i))
  have hp0 : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite T := Finite.of_equiv (∀ i, ZMod (p i ^ e i)) DFinsupp.equivFunOnFintype.symm
  let g : A ≃+ (Fin n → ℤ) × T := f.trans
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr (AddEquiv.refl T))
  have hidx := SingleFold.AbstractRank.index_rank_formula n g
  let π₁ : ((Fin n → ℤ) × T) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.fst ℤ (Fin n → ℤ) T
  have hπ₁_surj : Function.Surjective π₁ := fun v => ⟨(v, 0), rfl⟩
  have hker_tor : LinearMap.ker π₁ ≤ Submodule.torsion ℤ ((Fin n → ℤ) × T) := by
    intro x hx
    have hx1 : x.1 = 0 := hx
    have hord : 0 < addOrderOf x.2 := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x.2)
    refine ⟨⟨(addOrderOf x.2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    apply Prod.ext
    · change (addOrderOf x.2 : ℤ) • x.1 = 0
      rw [hx1, smul_zero]
    · change (addOrderOf x.2 : ℤ) • x.2 = 0
      simp
  have hfin_prod : Module.finrank ℤ ((Fin n → ℤ) × T) = n := by
    rw [← finrank_quotient_eq_of_le_torsion hker_tor,
      (π₁.quotKerEquivOfSurjective hπ₁_surj).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  have hfin_A : Module.finrank ℤ A = n := by
    rw [g.toIntLinearEquiv.finrank_eq, hfin_prod]
  have hker_pos : 1 ≤ Nat.card (SingleFold.AbstractRank.doubleKernel A) := Nat.card_pos
  rw [hfin_A, hidx]
  exact Nat.le_mul_of_pos_right _ hker_pos

/-- **Internal `2`-descent Mordell–Weil and sub-logarithmic conductor-radical rank helper over `ℚ`**
(used by `UniformWeierstrassPoints.weierstrass_uniform_rational_points_le`; deduces
Glas–Hochfilzer `arXiv:2401.04759v1` Conjecture 1.1 over `ℚ` from
`UnramifiedFieldCount.card_subfields_unramified_outside_le_rpow` via `ClassGroupsAndFields` in
`AndrewVSutherland/alpoge-anon-claude`; compare also Goel `hexagon:2612.01114v1`, Theorem A, and
for GRH-conditional context Mestre 1986, Brumer 1992, and Heath-Brown 1998):
For every `ε > 0`, there exist constants `C₁ > 0` and `C₂ > 0` depending only on `ε` such that for
every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`):
1. The Mordell–Weil group `W.toAffine.Point` is finitely generated (`AddGroup.FG W.toAffine.Point`);
2. `1 ≤ ellipticConductorRadical W` and the `2`-descent quotient size `|W(ℚ) / 2 W(ℚ)|` satisfies
   `((doubleRange W.toAffine.Point).index : ℝ) ≤ C₁ * (ellipticConductorRadical W : ℝ) ^ ε`;
3. The Mordell–Weil rank `Module.finrank ℤ W.toAffine.Point` satisfies
   `(Module.finrank ℤ W.toAffine.Point : ℝ) ≤ ε * Real.log (ellipticConductorRadical W : ℝ) + C₂`
   (in particular `rank W(ℚ) = o(log rad(N_W)) = o(log N_W)`). -/
lemma elliptic_rank_le_rpow_conductor {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
        AddGroup.FG W.toAffine.Point ∧
        1 ≤ ellipticConductorRadical W ∧
        ((SingleFold.AbstractRank.doubleRange W.toAffine.Point).index : ℝ) ≤
          C₁ * (ellipticConductorRadical W : ℝ) ^ ε ∧
        (Module.finrank ℤ W.toAffine.Point : ℝ) ≤
          ε * Real.log (ellipticConductorRadical W : ℝ) + C₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let η : ℝ := min ε (ε * Real.log 2)
  have hη_pos : 0 < η := lt_min hε (mul_pos hε hlog2_pos)
  obtain ⟨C₁, hC₁_pos, hcover₁⟩ := shortWeierstrass_exists_cover_card_le hε
  obtain ⟨C_η, hC_η_pos, hcover_η⟩ := shortWeierstrass_exists_cover_card_le hη_pos
  let C₂ : ℝ := |Real.log C_η| / Real.log 2 + 1
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun W _ => ?_⟩
  obtain ⟨A, B, C_var, hΔ, hmin, hC_var⟩ := exists_scalingMinimal_shortWeierstrass W
  letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
  let eqv : W.toAffine.Point ≃+ (shortWeierstrass A B).toAffine.Point :=
    (varChangePointEquiv W C_var).trans (by rw [hC_var])
  obtain ⟨F₁, hF₁_cov, hF₁_card⟩ := hcover₁ A B hΔ hmin
  obtain ⟨F_η, hF_η_cov, hF_η_card⟩ := hcover_η A B hΔ hmin
  have hcond_congr : ∀ (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic],
      W₁ = W₂ → ellipticConductorRadical W₁ = ellipticConductorRadical W₂ := by
    rintro W₁ _ _ _ rfl; congr
  have hN_eq : ellipticConductorRadical (shortWeierstrass A B) = ellipticConductorRadical W := by
    rw [hcond_congr (shortWeierstrass A B) (C_var • W) hC_var.symm, ellipticConductorRadical_smul]
  have hN_pos : 1 ≤ ellipticConductorRadical W := ellipticConductorRadical_pos W
  -- Transfer finite mod-2 cover F₁ back to W.toAffine.Point for Mordell-Weil finite generation:
  let F_W : Finset W.toAffine.Point := F₁.image eqv.symm
  have hF_W_cov : ∀ P : W.toAffine.Point, ∃ R ∈ F_W, ∃ Q, P = R + (2 : ℕ) • Q := by
    intro P
    obtain ⟨R', hR', Q', hPQ'⟩ := hF₁_cov (eqv P)
    refine ⟨eqv.symm R', Finset.mem_image.mpr ⟨R', hR', rfl⟩, eqv.symm Q', ?_⟩
    apply eqv.injective
    simp [map_add, map_nsmul, hPQ']
  obtain ⟨_, _, hnn, hpara, hnsmul⟩ := ellipticCanonicalHeight_properties W
  haveI hFG : AddGroup.FG W.toAffine.Point :=
    SingleFold.HeightDescent.finitely_generated (ellipticCanonicalHeight W) hnn hpara
      (fun P => by have h2 := hnsmul P 2; norm_num at h2; exact h2) F_W hF_W_cov
  have hidx_eq : (SingleFold.AbstractRank.doubleRange W.toAffine.Point).index =
      (SingleFold.AbstractRank.doubleRange (shortWeierstrass A B).toAffine.Point).index :=
    SingleFold.AbstractRank.doubleRange_index_equiv eqv
  have hidx_le₁ :
      ((SingleFold.AbstractRank.doubleRange W.toAffine.Point).index : ℝ) ≤
        C₁ * (ellipticConductorRadical W : ℝ) ^ ε := by
    rw [hidx_eq, ← hN_eq]
    have hnat := SingleFold.AbstractRank.index_le_of_cover _ F₁ hF₁_cov
    exact (Nat.cast_le.mpr hnat).trans hF₁_card
  have hrank_le :
      (Module.finrank ℤ W.toAffine.Point : ℝ) ≤
        ε * Real.log (ellipticConductorRadical W : ℝ) + C₂ := by
    have hpow_nat : 2 ^ Module.finrank ℤ W.toAffine.Point ≤ F_η.card := by
      calc 2 ^ Module.finrank ℤ W.toAffine.Point
          ≤ (SingleFold.AbstractRank.doubleRange W.toAffine.Point).index :=
            pow_two_finrank_le_doubleRange_index W.toAffine.Point
        _ = (SingleFold.AbstractRank.doubleRange (shortWeierstrass A B).toAffine.Point).index :=
            hidx_eq
        _ ≤ F_η.card := SingleFold.AbstractRank.index_le_of_cover _ F_η hF_η_cov
    have hpow_R : (2 : ℝ) ^ Module.finrank ℤ W.toAffine.Point ≤
        C_η * (ellipticConductorRadical W : ℝ) ^ η := by
      rw [← hN_eq]
      exact (by exact_mod_cast hpow_nat : (2 : ℝ) ^ _ ≤ (F_η.card : ℝ)).trans hF_η_card
    have hN_posR : (0 : ℝ) < (ellipticConductorRadical W : ℝ) := by exact_mod_cast hN_pos
    have hlog_le := Real.log_le_log (by positivity) hpow_R
    rw [Real.log_pow, Real.log_mul hC_η_pos.ne' (Real.rpow_pos_of_pos hN_posR η).ne',
      Real.log_rpow hN_posR] at hlog_le
    have hη_le : η ≤ ε * Real.log 2 := min_le_right _ _
    have hlogN_nn : 0 ≤ Real.log (ellipticConductorRadical W : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hN_pos)
    have hlogC_le : Real.log C_η ≤ |Real.log C_η| := le_abs_self _
    have hmul_le : (Module.finrank ℤ W.toAffine.Point : ℝ) * Real.log 2 ≤
        (ε * Real.log (ellipticConductorRadical W : ℝ) + C₂) * Real.log 2 := by
      dsimp only [C₂]
      have hcancel : (|Real.log C_η| / Real.log 2 + 1) * Real.log 2 =
          |Real.log C_η| + Real.log 2 := by
        field_simp
      rw [add_mul, hcancel]
      have h1 : η * Real.log (ellipticConductorRadical W : ℝ) ≤
          (ε * Real.log 2) * Real.log (ellipticConductorRadical W : ℝ) :=
        mul_le_mul_of_nonneg_right hη_le hlogN_nn
      linarith
    exact le_of_mul_le_mul_right hmul_le hlog2_pos
  exact ⟨hFG, hN_pos, hidx_le₁, hrank_le⟩

end TruthMines.DelPezzoDegreeOne.WeierstrassFibre
