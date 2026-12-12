/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.HyperellipticRiemannRochAndPlaneGenus.WeierstrassAndHyperellipticPlaneGenusSettlement

/-!
# Named Questions and Frontier for Arbitrary-Genus Hyperelliptic Riemann–Roch and Weierstrass `PlaneGenus`

In `EffectiveMordell.lean` (lines 17–123) and `EffectiveMordellSharp.lean` (lines 71–83) of Levent
Alpöge's public 41-statement archive (`statements_only.tar.gz`, 2026-12-07), the full statement
`EffectiveMordell.Statement` decomposes into `CurveHeights.Plane ∧ SmoothCurve.PlaneGenus`, where
`SmoothCurve.PlaneGenus` compares two completely distinct definitions of curve genus over
`AlgebraicNumbers = AlgebraicClosure ℚ`:

1. `PlaneModel.Genus Ω g`, defined purely valuatively via asymptotic Riemann–Roch
   `finrank AlgebraicNumbers (span {x : Ω | ∀ v : Place Ω, x ≠ 0 → v x ≤ exp (D v)}) + g = D.degree + 1`
   for all divisors `D : Place Ω →₀ ℤ` of degree `D.degree > N`; and
2. `SmoothCurve.genus C = finrank AlgebraicNumbers C.forms`, defined scheme-theoretically via
   `Scheme.{0}` morphisms `C.hom : C.X ⟶ Spec (.of AlgebraicNumbers)` carrying
   `[SmoothOfRelativeDimension 1]`, `[IsProper]`, and `[GeometricallyIntegral]`, with global Kähler
   differentials `C.forms = ⨅ x : C.X, formsOn AlgebraicNumbers (localRing x)`.

Smooth projective plane curves of degree `d` have genus `(d - 1)(d - 2) / 2`, skipping genus
`g = 2` completely (`g = 1` at `d = 3`, jumping directly to `g ≥ 3` at `d ≥ 4`) and missing all
singular-at-infinity hyperelliptic plane models `Y² + P(X) Y = Q(X)` of discriminant degree
`d ≥ 5`.

This module registers our four unconditionally settled theorems for `#frontier`:

* `HyperellipticValuativeRiemannRochTheorem`: `PlaneModel.Genus (HyperField H) g` at the sharp
  threshold `N = 2g - 1` for **every** genus `g ≥ 0` and every monic squarefree odd-degree
  polynomial `H : OddHyperPoly g` (`deg = 2g + 1`).
* `HyperellipticSmoothCurveKaehlerGenusEquality`: explicit two-chart `Scheme.{0}` `SmoothCurve`
  gluing `H.hyperSmoothCurve` with `(H.hyperSmoothCurve).field ≃ₐ[AlgebraicNumbers] HyperField H`,
  exact Kähler genus `(H.hyperSmoothCurve).genus = g`, and universal upper bound `C.genus ≤ g` for
  every `SmoothCurve` birational to `HyperField H`.
* `WeierstrassPlaneGenusAndPunctureTypeSettlement`: unconditional `HasLargeHeight ↔ 5 ≤ d`,
  `HasModel ↔ 5 ≤ d`, `PlaneGenusAt (weierstrassPlanePoly P Q)`, and exact
  `IntegralPoints.Type' (weierstrassPlanePoly P Q) ((d - 1) / 2) (2 - d % 2)` across **all**
  general Weierstrass plane curves `Y² + P(X) Y - Q(X) = 0` with squarefree discriminant
  `D(X) = P(X)² + 4 Q(X)` of arbitrary degree `d ≥ 1` (covering both odd `d = 2g + 1` and even
  `d = 2g + 2`, including genus `g = 2` at `d = 5, 6` and every genus `g ≥ 2`).
* `WeierstrassPolynomialCurvePicardDichotomy`: exact polynomial-curve Picard/Siegel dichotomy
  showing that `weierstrassPlanePoly P Q = 0` admits a nonconstant polynomial curve in
  `AlgebraicNumbers[X]²` if and only if `(P² + 4 Q).natDegree = 1` (`(g, n) = (0, 1)`).

together with the remaining open frontiers:

* `GeneralPlaneGenusComparisonQuestion`: full `SmoothCurve.PlaneGenus` across arbitrary irreducible
  bivariate polynomials `G : MvPolynomial (Fin 2) AlgebraicNumbers` (requiring general plane-curve
  desingularization and general function-field Riemann–Roch / Serre duality).
* `AlpogeEffectiveMordellJointConjecture`: `EffectiveMordellReleased.JointStatement`, the explicit
  effective height bound on rational points of genus-`≥ 2` curves over number fields.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HyperellipticRiemannRochAndPlaneGenus

open EffectiveMordellReleased
open EffectiveMordellReleased.Arithmetic
open EffectiveMordellReleased.Arithmetic.PlaneModel
open EffectiveMordellSharpReleased.Arithmetic.IntegralPoints

/-! ## Settled questions -/

/-- **Arbitrary-Genus Valuative Riemann–Roch for Hyperelliptic Function Fields**:
for every `g : ℕ` and every monic squarefree polynomial `H : OddHyperPoly g` of degree `2g + 1`
over `AlgebraicNumbers`, `PlaneModel.Genus (HyperField H) g` holds unconditionally. -/
@[open_question, search_keys "hyperelliptic Riemann-Roch" "PlaneModel.Genus" "EffectiveMordell" "function field valuations" "OddHyperPoly"]
def HyperellipticValuativeRiemannRochTheorem : Prop :=
  ∀ (g : ℕ) (H : OddHyperPoly g), Genus (HyperField H) g

/-- Proof of `HyperellipticValuativeRiemannRochTheorem` from `OddHyperPoly.genus_hyperField`. -/
theorem hyperellipticValuativeRiemannRochTheorem_proved :
    HyperellipticValuativeRiemannRochTheorem :=
  fun _ H => H.genus_hyperField

/-- **Two-Chart `Scheme.{0}` Smooth Proper Hyperelliptic Model and Exact Kähler Genus `g`**:
for every `g : ℕ` and every `H : OddHyperPoly g`, the glued two-chart `SmoothCurve AlgebraicNumbers`
model `H.hyperSmoothCurve` has function field `AlgebraicNumbers`-isomorphic to `HyperField H` and
satisfies `(H.hyperSmoothCurve).genus = g`, while every `C : SmoothCurve AlgebraicNumbers` whose
function field is `AlgebraicNumbers`-isomorphic to `HyperField H` satisfies `C.genus ≤ g`. -/
@[open_question, search_keys "SmoothCurve.genus" "KaehlerDifferential" "hyperelliptic curve scheme" "EffectiveMordell" "PlaneGenus"]
def HyperellipticSmoothCurveKaehlerGenusEquality : Prop :=
  ∀ (g : ℕ) (H : OddHyperPoly g),
    Nonempty ((H.hyperSmoothCurve).field ≃ₐ[AlgebraicNumbers] HyperField H) ∧
      (H.hyperSmoothCurve).genus = g ∧
      ∀ (C : SmoothCurve AlgebraicNumbers),
        Nonempty (C.field ≃ₐ[AlgebraicNumbers] HyperField H) → C.genus ≤ g

/-- Proof of `HyperellipticSmoothCurveKaehlerGenusEquality`. -/
theorem hyperellipticSmoothCurveKaehlerGenusEquality_proved :
    HyperellipticSmoothCurveKaehlerGenusEquality :=
  fun _ H =>
    ⟨⟨H.hyperSmoothCurve_field_equiv⟩,
     H.hyperSmoothCurve_genus_eq,
     fun C ⟨e⟩ => H.smoothCurve_genus_le_of_algEquiv_hyperField C e⟩

/-- **Unconditional `PlaneGenusAt` and Exact `IntegralPoints.Type'` Puncture Law for Arbitrary-Degree
Squarefree General Weierstrass Plane Curves**:
for every `P Q : Polynomial AlgebraicNumbers` with `Squarefree (P² + 4 Q)` and
`d = (P² + 4 Q).natDegree ≥ 1`, `HasLargeHeight (weierstrassPlanePoly P Q) ↔ 5 ≤ d`,
`HasModel (weierstrassPlanePoly P Q) ↔ 5 ≤ d`, `PlaneGenusAt (weierstrassPlanePoly P Q)` holds,
and `IntegralPoints.Type' (weierstrassPlanePoly P Q) ((d - 1) / 2) (2 - d % 2)` holds. -/
@[open_question, search_keys "SmoothCurve.PlaneGenus" "HasLargeHeight" "HasModel" "IntegralPoints.Type'" "Weierstrass hyperelliptic curve"]
def WeierstrassPlaneGenusAndPunctureTypeSettlement : Prop :=
  ∀ (P Q : Polynomial AlgebraicNumbers),
    Squarefree (weierstrassDisc P Q) →
    1 ≤ (weierstrassDisc P Q).natDegree →
    let d := (weierstrassDisc P Q).natDegree
    (HasLargeHeight (weierstrassPlanePoly P Q) ↔ 5 ≤ d) ∧
      (HasModel (weierstrassPlanePoly P Q) ↔ 5 ≤ d) ∧
      PlaneGenusAt (weierstrassPlanePoly P Q) ∧
      Type' (weierstrassPlanePoly P Q) ((d - 1) / 2) (2 - d % 2)

/-- Proof of `WeierstrassPlaneGenusAndPunctureTypeSettlement` from
`weierstrass_planeGenus_and_type'_settlement`. -/
theorem weierstrassPlaneGenusAndPunctureTypeSettlement_proved :
    WeierstrassPlaneGenusAndPunctureTypeSettlement :=
  fun _ _ hsq hdeg => weierstrass_planeGenus_and_type'_settlement hsq hdeg

/-- **Exact Polynomial-Curve Genus/Puncture Dichotomy for General Weierstrass Plane Curves**:
for every `P Q : Polynomial AlgebraicNumbers` with `Squarefree (P² + 4 Q)` and
`1 ≤ (P² + 4 Q).natDegree`, the affine curve `weierstrassPlanePoly P Q = 0` admits a nonconstant
polynomial point `(A(t), B(t)) ∈ AlgebraicNumbers[X]²` if and only if
`(P² + 4 Q).natDegree = 1` (equivalently `(g, n) = (0, 1)`). -/
@[open_question, search_keys "polynomial points hyperelliptic curve" "function field Siegel theorem" "weierstrassPlanePoly" "Picard theorem affine curve"]
def WeierstrassPolynomialCurvePicardDichotomy : Prop :=
  ∀ (P Q : Polynomial AlgebraicNumbers),
    Squarefree (weierstrassDisc P Q) →
    1 ≤ (weierstrassDisc P Q).natDegree →
      ((∃ A B : Polynomial AlgebraicNumbers,
          (1 ≤ A.natDegree ∨ 1 ≤ B.natDegree) ∧
            MvPolynomial.aeval ![A, B] (weierstrassPlanePoly P Q) = 0) ↔
        (weierstrassDisc P Q).natDegree = 1)

/-- Proof of `WeierstrassPolynomialCurvePicardDichotomy` from
`weierstrass_exists_nonconstant_poly_point_iff`. -/
theorem weierstrassPolynomialCurvePicardDichotomy_proved :
    WeierstrassPolynomialCurvePicardDichotomy :=
  fun _ _ hsq hdeg => weierstrass_exists_nonconstant_poly_point_iff hsq hdeg

/-! ## Open next questions in the vein -/

/-- **Full `SmoothCurve.PlaneGenus` Equivalence Across Arbitrary Plane Curves**:
for **every** `G : MvPolynomial (Fin 2) AlgebraicNumbers` (including arbitrary singular plane
curves beyond squarefree Weierstrass / hyperelliptic families), does `PlaneModel.HasLargeHeight G`
coincide with `EffectiveMordellReleased.HasModel G`? -/
@[open_question, search_keys "SmoothCurve.PlaneGenus" "EffectiveMordell" "plane curve desingularization" "Riemann-Roch Kaehler differentials" "Levent Alpoge"]
def GeneralPlaneGenusComparisonQuestion : Prop :=
  SmoothCurve.PlaneGenus

/-- **Effective Mordell Conjecture (`EffectiveMordell.JointStatement`, Alpöge 2026)**:
does the explicit effective height bound `EffectiveMordellReleased.JointStatement` hold for all
number fields `K` and all plane curves `G : MvPolynomial (Fin 2) K` satisfying
`HasModel (MvPolynomial.map i G)`? -/
@[open_question, search_keys "Effective Mordell conjecture" "Effective Faltings" "EffectiveMordell.JointStatement" "Levent Alpoge" "CurveHeights.Plane"]
def AlpogeEffectiveMordellJointConjecture : Prop :=
  EffectiveMordellReleased.JointStatement

end TruthMines.HyperellipticRiemannRochAndPlaneGenus
