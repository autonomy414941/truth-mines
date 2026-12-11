/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.PlaneGenusValuativeAndSchemeComparison.PlaneGenusRationalCurveFamilies

/-!
# Named Questions and Frontier for `EffectiveMordell.PlaneGenus` Valuative & Scheme Comparison

Registers the open conjectures from Levent Alpöge's December 7, 2026 `EffectiveMordell.lean`
and the unconditional pure-kernel theorems proved in
`TruthMines.PlaneGenusValuativeAndSchemeComparison`:

* `AlpogeEffectiveMordellPlaneGenus` (**open**): Alpöge's `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`
  equivalence across all bivariate polynomials `G : MvPolynomial (Fin 2) AlgebraicNumbers`
  (remaining open for curves whose normalization has genus `g = 1` or `g ≥ 2`).
* `AlpogeEffectiveMordellStatement` (**open**): Alpöge's full `EffectiveMordell.Statement`
  (`CurveHeights.Plane ∧ SmoothCurve.PlaneGenus`).
* `OstrowskiValuativeRiemannRochAndLurothPlaneModel` (**proved**): uniqueness of `PlaneModel.Genus`
  under `Nonempty (Place K)`, full Ostrowski classification `AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers)`,
  unconditional valuative Riemann–Roch `Genus (RatFunc AlgebraicNumbers) 0` (hence
  `Genus (RatFunc AlgebraicNumbers) g ↔ g = 0`), and the Gauss–Lüroth function-field uniqueness
  theorem refuting `HasLargeHeight G` whenever `G` admits a non-constant `RatFunc AlgebraicNumbers`
  point.
* `ProperCurveValuativeCenterAndUnicursalFormsVanishing` (**proved**): equivalence
  `EffectiveMordell.Statement ↔ JointStatement ∧ SmoothCurve.PlaneGenus`, the proper-scheme
  valuative center theorem (`smoothCurve_exists_center_localRing_le`,
  `smoothCurve_forms_le_iInf_valuationSubring`) via `AlgebraicGeometry.IsProper.eq_valuativeCriterion`
  over arbitrary fields `F`, and unconditional Kähler differential vanishing `C.forms = ⊥` and
  `C.genus = 0` for every `C : SmoothCurve k` with `C.field ≃ₐ[k] RatFunc k` over arbitrary fields `k`.
* `EffectiveMordellPlaneGenusFiveInfiniteFamilies` (**proved**): unconditional settlement of
  `PlaneGenusAt G` (`HasLargeHeight G ↔ HasModel G`) for every curve admitting a non-constant
  `RatFunc AlgebraicNumbers` point and across five infinite families of plane curves:
  `Y`-linear rational graphs (`G.degreeOf 1 ≤ 1`), `X`-linear rational graphs (`G.degreeOf 0 ≤ 1`),
  all weighted-binomial and cuspidal curves `C c₁ * X 1 ^ p + C c₂ * X 0 ^ q`, all degree-`d`
  monoid curves (`1 ≤ d`, multiplicity `≥ d - 1` at `(x₀, y₀)`), all curves of total degree `≤ 2`
  (constants, lines, and conics), and all singular cubic curves (`totalDegree ≤ 3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PlaneGenusValuativeAndSchemeComparison

open EffectiveMordellReleased
open EffectiveMordellReleased.Arithmetic
open EffectiveMordellReleased.Arithmetic.PlaneModel
open MvPolynomial

/-! ## Open frontier questions -/

/-- Open frontier statement: Alpöge's `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`
across arbitrary bivariate polynomials `G : MvPolynomial (Fin 2) AlgebraicNumbers`. -/
@[open_question, search_keys "EffectiveMordell" "SmoothCurve.PlaneGenus" "HasLargeHeight" "PlaneModel.Genus" "Alpoge"]
def AlpogeEffectiveMordellPlaneGenus : Prop :=
  SmoothCurve.PlaneGenus

/-- Open frontier statement: Alpöge's full `EffectiveMordell.Statement`
(`CurveHeights.Plane ∧ SmoothCurve.PlaneGenus`). -/
@[open_question, search_keys "EffectiveMordell.Statement" "CurveHeights.Plane" "effective Mordell" "Faltings" "Alpoge"]
def AlpogeEffectiveMordellStatement : Prop :=
  EffectiveMordellReleased.Statement

/-! ## Settled questions -/

/-- **Ostrowski Place Classification, Valuative Riemann–Roch `Genus (RatFunc AlgebraicNumbers) 0`,
and Gauss–Lüroth Function-Field Uniqueness**:
(1) for every `AlgebraicNumbers`-field `K` with `Nonempty (Place K)`, `Genus K g₁` and `Genus K g₂`
imply `g₁ = g₂`;
(2) the places of `RatFunc AlgebraicNumbers` stand in bijection with `AlgebraicNumbers ⊕ Unit`,
and `Genus (RatFunc AlgebraicNumbers) g ↔ g = 0`; and
(3) every plane curve `G` admitting a non-constant `(f₀, g₀) ∈ (RatFunc AlgebraicNumbers)²`
satisfies `¬ HasLargeHeight G`. -/
@[open_question, search_keys "RatFunc.Ostrowski" "valuative Riemann-Roch" "PlaneModel.Genus" "Luroth" "HasLargeHeight"]
def OstrowskiValuativeRiemannRochAndLurothPlaneModel : Prop :=
  (∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K],
    Nonempty (Place K) → ∀ {g₁ g₂ : ℕ}, Genus K g₁ → Genus K g₂ → g₁ = g₂) ∧
  (Nonempty (AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers)) ∧
    ∀ g : ℕ, Genus (RatFunc AlgebraicNumbers) g ↔ g = 0) ∧
  (∀ (G : MvPolynomial (Fin 2) AlgebraicNumbers) (f₀ g₀ : RatFunc AlgebraicNumbers),
    (f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers))) →
    MvPolynomial.aeval ![f₀, g₀] G = 0 →
    ¬ HasLargeHeight G)

theorem ostrowskiValuativeRiemannRochAndLurothPlaneModel_proved :
    OstrowskiValuativeRiemannRochAndLurothPlaneModel :=
  ⟨fun _ _ _ hne _ _ hg₁ hg₂ => genus_unique_of_nonempty_place hne hg₁ hg₂,
   ⟨⟨ratFuncPlaceEquiv⟩, genus_ratFunc_iff⟩,
   fun _ _ _ hnc hG => not_hasLargeHeight_of_exists_nonconst_ratFunc_point hnc hG⟩

/-- **Proper-Scheme Valuative Center Theorem and Unicursal Kähler Differential Vanishing
(`C.forms = ⊥`, `C.genus = 0`) Over Arbitrary Fields**:
(1) `EffectiveMordell.Statement ↔ JointStatement ∧ SmoothCurve.PlaneGenus`;
(2) over every field `F`, every `C : SmoothCurve F`, and every `F`-valuation subring
`O : ValuationSubring C.field`, there exists `x : C.X` with `SmoothCurve.localRing x ≤ O.toSubring`
and `C.forms ≤ formsOn F (O : Set C.field)`; and
(3) over every field `k` (arbitrary characteristic), every `C : SmoothCurve k` with
`C.field ≃ₐ[k] RatFunc k` satisfies `C.forms = ⊥` and `C.genus = 0`. -/
@[open_question, search_keys "IsProper.eq_valuativeCriterion" "SmoothCurve.forms" "KaehlerDifferential" "SmoothCurve.genus" "EffectiveMordell"]
def ProperCurveValuativeCenterAndUnicursalFormsVanishing : Prop :=
  (EffectiveMordellReleased.Statement ↔ JointStatement ∧ SmoothCurve.PlaneGenus) ∧
  (∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring C.field),
    (∀ a : F, algebraMap F C.field a ∈ O) →
      (∃ x : C.X, SmoothCurve.localRing x ≤ O.toSubring) ∧
        C.forms ≤ SmoothCurve.formsOn F (O : Set C.field)) ∧
  (∀ (k : Type) [Field k] (C : SmoothCurve k),
    Nonempty (C.field ≃ₐ[k] RatFunc k) → C.forms = ⊥ ∧ C.genus = 0)

theorem properCurveValuativeCenterAndUnicursalFormsVanishing_proved :
    ProperCurveValuativeCenterAndUnicursalFormsVanishing :=
  ⟨effectiveMordell_statement_iff_joint_and_planeGenus,
   fun _ _ C O hF =>
     ⟨smoothCurve_exists_center_localRing_le C O hF,
      smoothCurve_forms_le_formsOn_valuationSubring C O hF⟩,
   fun _ _ C ⟨e⟩ =>
     ⟨smoothCurve_forms_eq_bot_of_algEquiv_ratFunc C e,
      smoothCurve_genus_eq_zero_of_algEquiv_ratFunc C e⟩⟩

/-- **Unconditional `EffectiveMordell.PlaneGenus` Settlement Across Five Infinite Plane-Curve
Families**:
`PlaneGenusAt G` (`HasLargeHeight G ↔ HasModel G`) holds unconditionally whenever `G` admits a
non-constant `RatFunc AlgebraicNumbers` point, and in particular across all `Y`-linear curves
(`G.degreeOf 1 ≤ 1`), all `X`-linear curves (`G.degreeOf 0 ≤ 1`), all weighted-binomial / cuspidal
curves `C c₁ * X 1 ^ p + C c₂ * X 0 ^ q`, all degree-`d` monoid curves (`1 ≤ d`, multiplicity
`≥ d - 1` at `(x₀, y₀)`), all plane curves of total degree `≤ 2` (constants, lines, and conics),
and all singular cubic plane curves (`G.totalDegree ≤ 3`). -/
@[open_question, search_keys "EffectiveMordell.PlaneGenus" "PlaneGenusAt" "monoid curve" "singular cubic" "cuspidal curve"]
def EffectiveMordellPlaneGenusFiveInfiniteFamilies : Prop :=
  (∀ (G : MvPolynomial (Fin 2) AlgebraicNumbers) (f₀ g₀ : RatFunc AlgebraicNumbers),
    (f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers))) →
    MvPolynomial.aeval ![f₀, g₀] G = 0 →
    PlaneGenusAt G) ∧
  (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.degreeOf 1 ≤ 1 → PlaneGenusAt G) ∧
  (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.degreeOf 0 ≤ 1 → PlaneGenusAt G) ∧
  (∀ (c₁ c₂ : AlgebraicNumbers) (p q : ℕ),
    PlaneGenusAt (MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ p +
      MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q)) ∧
  (∀ {d : ℕ}, 1 ≤ d → ∀ (x₀ y₀ : AlgebraicNumbers) (G : MvPolynomial (Fin 2) AlgebraicNumbers),
    (∀ m ∈ (MvPolynomial.aeval
        ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G).support,
      d - 1 ≤ m 0 + m 1 ∧ m 0 + m 1 ≤ d) →
    PlaneGenusAt G) ∧
  (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.totalDegree ≤ 2 → PlaneGenusAt G) ∧
  (∀ (G : MvPolynomial (Fin 2) AlgebraicNumbers) (x₀ y₀ : AlgebraicNumbers),
    G.totalDegree ≤ 3 →
    MvPolynomial.aeval ![x₀, y₀] G = 0 →
    MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (0 : Fin 2) G) = 0 →
    MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (1 : Fin 2) G) = 0 →
    PlaneGenusAt G)

theorem effectiveMordellPlaneGenusFiveInfiniteFamilies_proved :
    EffectiveMordellPlaneGenusFiveInfiniteFamilies :=
  ⟨fun _ _ _ hnc hG => planeGenusAt_of_exists_nonconst_ratFunc_point hnc hG,
   planeGenusAt_five_infinite_families⟩

end TruthMines.PlaneGenusValuativeAndSchemeComparison
