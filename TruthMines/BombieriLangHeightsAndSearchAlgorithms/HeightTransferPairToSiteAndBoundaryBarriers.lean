/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import TruthMines.BombieriLangHeightsAndSearchAlgorithms.SearchAlgorithmsAndTopLevelCollapse

/-!
# `BombieriLangHeights` Exact 3-to-2 `Statement` Collapse, `Pair → Site` Dual-Derivation Height Transfer, `LevelWith → LangVojtaWith` Deduction, and `ℙ¹_ℚ` Degenerate-Boundary Barrier

This module formalizes the remaining primary-source architecture of Levent Alpöge's December 7,
2026 `BombieriLangHeights.lean` (lines 30–214, 253–296, 302–390, 419–431) and proves four
unconditional structural and reduction theorems:

1. **Exact Non-Weakening 3-to-2 Collapse of `BombieriLangHeights.Statement`
   (`bombieriLangHeightsStatement_iff_two_clauses`)**:
   Combines the verbatim 2-clause `AlpogeWithForms`, 7-clause `AlpogeFromEquations`, and
   `AlpogeExplicitlyComputed` with `projectiveHyperbolic_imp_explicitlyComputed` to collapse
   `BombieriLangHeights.Statement` without weakening into `AlpogeWithForms ∧ AlpogeFromEquations`.
2. **Exact `AbcStatement.Pair` $\to$ `HeightTransfer.Site` Dual-Derivation Construction
   (`pairBounded_isTranscendenceBasis`, `siteOfPairBounded`,
   `siteOfPairBounded_volume_eq_logJacobian_mul`, `isSection_siteOfPairBounded_of_isDivisorialForm`)**:
   Proves that `AlpogePairBounded g P T` upgrades `P.x ∘ T` to a full transcendence basis of
   `P.K / ℚ`, proves via characteristic-`0` `minpoly` separability and Jacobian matrix inversion
   that `Derivation ℚ P.K P.K` admits an explicit dual basis `D_dual` satisfying
   `D_dual i (P.x (T j)) = if i = j then 1 else 0`, builds `X = siteOfPairBounded P T : AlpogeSite P.M`
   satisfying `X.Size g` and `X.volume u = P.logJacobian u * B.det` (`B.det ≠ 0`), and transfers
   `AlpogeIsDivisorialForm P m 0 (f i)` into `X.IsSection P.g m 0 (B.det ^ m * f i)`.
3. **Cross-Clause Deduction `ProjectiveHeights.LevelWith G → DivisorialModels.LangVojtaWith G`
   & Weight-`0` Curve Vacuity (`levelWith_imp_langVojtaWith_posWeight`,
   `isDivisorialForm_zero_weight_dim_one_isIntegral`,
   `not_isDivisorialForm_zero_weight_indep_dim_one`, `levelWith_imp_langVojtaWith_dim_one`)**:
   Proves that for **every** growth schedule `G : ℕ → ℕ`, `AlpogeProjectiveLevelWith G`
   unconditionally implies the positive-weight (`0 < m`) slice of `AlpogeLangVojtaWith G` in all
   dimensions `P.n` (without needing `QuotOfSize`). Moreover, in curve dimension `P.n = 1`, proves
   via `iInf_valuationSubring_superset` that `AlpogeIsDivisorialForm P 0 0 f` forces `IsIntegral ℚ f`,
   making the `m = 0` hypothesis of `AlpogeLangVojtaWith G` incompatible with
   `AlgebraicIndependent ℚ (fun i : Fin 1 => f i.succ / f 0)` and establishing the full all-weight
   (`∀ m : ℕ`) curve deduction.
4. **Unit-Boundary Vanishing, `LogGeneral → IsGeneralType`, & Sharp `ℙ¹_ℚ` Degenerate-Boundary
   Barrier (`alpogeCount_const_one_eq_zero`, `alpogeBrodyBoundary_const_one_eq_zero`,
   `logGeneral_const_one_imp_isGeneralType`, `ratFunc_isLogGeneralType_of_vanishing_boundary`)**:
   Proves that unit boundary `B = ![1]` at degree `e = 0` collapses `count` and `Brody.boundary` to
   `0` and forces `AlpogeLogGeneral X (![1]) 0 → AlpogeIsGeneralType ℚ X.K X.n`, whereas whenever
   the boundary polynomials vanish on `X.x` (`∀ j, aeval X.x (B j) = 0`, omitting the properness
   guard `∃ j, aeval X.x (B j) ≠ 0`), `AlpogeOffBoundary` collapses to `False` across all valuation
   subrings and `ℙ¹_ℚ` (`RatFunc ℚ`) satisfies `AlpogeIsLogGeneralType` via the logarithmic 1-form
   pair `(dX / X, d(X - 1) / (X - 1))`.
-/

set_option autoImplicit false

namespace TruthMines.BombieriLangHeightsAndSearchAlgorithms

open scoped BigOperators Classical IntermediateField Polynomial
open IsDedekindDomain Module MvPolynomial NumberField

/-! ## 1. Verbatim `BombieriLangHeights` geometric, divisorial, site, and equation definitions -/

/-- Verbatim `SchemeSetting.wedgeD` (`BombieriLangHeights.lean` line 36). -/
noncomputable def alpogeWedgeD (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

/-- Verbatim `SchemeSetting.PluriForm` (`BombieriLangHeights.lean` line 40). -/
abbrev AlpogePluriForm (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) : Type :=
  TensorPower K m (⋀[K]^n (Ω[K⁄k]))

/-- Verbatim `SchemeSetting.IsRegularOn` (`BombieriLangHeights.lean` line 42). -/
def AlpogeIsRegularOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (n m : ℕ) (S : Set K) (ω : AlpogePluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
    (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
    ω = ∑ a, c a •
      (PiTensorProduct.tprod K (fun e => alpogeWedgeD k n (z a e)) : AlpogePluriForm k K n m)

/-- Verbatim `SchemeSetting.HasTrdeg` (`BombieriLangHeights.lean` line 48). -/
def AlpogeHasTrdeg (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  ∃ s : Fin n → K, IsTranscendenceBasis k s

/-- Verbatim `SchemeSetting.IsDivisorial` (`BombieriLangHeights.lean` line 50). -/
def AlpogeIsDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧
  ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

/-- Verbatim `SchemeSetting.IndependentRatios` (`BombieriLangHeights.lean` line 54). -/
def AlpogeIndependentRatios (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (n m : ℕ) (ω : Fin (n + 1) → AlpogePluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

/-- Verbatim `SchemeSetting.IsGeneralType` (`BombieriLangHeights.lean` line 58). -/
def AlpogeIsGeneralType (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  AlpogeHasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → AlpogePluriForm k K n m),
    AlpogeIndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), AlpogeIsDivisorial k n O →
      AlpogeIsRegularOn k n m (O : Set K) (ω i)

/-- Verbatim `AbcStatement.Pair` (`BombieriLangHeights.lean` line 68). -/
structure AlpogeAbcPair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  der : Module.Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, MvPolynomial.aeval x (g j) ≠ 0

attribute [instance] AlpogeAbcPair.field AlpogeAbcPair.charZero

namespace AlpogeAbcPair

variable (P : AlpogeAbcPair)

/-- Verbatim `Pair.chart` (`BombieriLangHeights.lean` line 91). -/
def chart (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

/-- Verbatim `Pair.RegularAt` (`BombieriLangHeights.lean` line 93). -/
def RegularAt (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (y : P.K) : Prop :=
  ∃ s : P.chart b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chart b

/-- Verbatim `Pair.UnitOff` (`BombieriLangHeights.lean` line 96). -/
def UnitOff (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ,
    P.RegularAt b q (MvPolynomial.aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.RegularAt b q (MvPolynomial.aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

/-- Verbatim `Pair.logJacobian` (`BombieriLangHeights.lean` line 100). -/
noncomputable def logJacobian (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.der j (u i) / u i).det

/-- Verbatim `Pair.IsLogForm` (`BombieriLangHeights.lean` line 102). -/
def IsLogForm (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.RegularAt b q (c a)) ∧ (∀ a e i, P.UnitOff b q (u a e i)) ∧
    f / P.x b ^ k = ∑ a, c a * ∏ e, P.logJacobian (u a e)

/-- Verbatim `Pair.truncCount` (`BombieriLangHeights.lean` line 107). -/
noncomputable def truncCount {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (MvPolynomial.aeval y (P.g j)) <
        v.valuation F (y b) ^ P.deg j),
    Real.log (Ideal.absNorm v.asIdeal)) / (Module.finrank ℚ F : ℝ)

end AlpogeAbcPair

/-- Verbatim `EffectiveForm.PairBounded` (`BombieriLangHeights.lean` line 122). -/
def AlpogePairBounded (g : ℕ) (P : AlpogeAbcPair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧
  (∀ b, AlpogeAlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, AlpogeBounded g (P.g j)

/-- Verbatim `ExplicitHeights.FormsBounded` (`BombieriLangHeights.lean` line 135). -/
def AlpogeFormsBounded (g : ℕ) (P : AlpogeAbcPair) (T : Fin P.n → Fin (P.M + 1))
    (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  AlpogePairBounded g P T ∧ m + k + N ≤ g ∧
  ∀ i, AlpogeQuotOfSize g P.x (f i / P.logJacobian (P.x ∘ T) ^ m)

/-- Verbatim `ExplicitHeights.LangBound` (`BombieriLangHeights.lean` line 138). -/
def AlpogeLangBound
    (Q : ℕ → ∀ (P : AlpogeAbcPair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop)
    (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : AlpogeAbcPair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ)
      (f : Fin (P.n + 1) → P.K),
    AlpogeFormsBounded g P T m 0 f →
    Q g P m f →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      AlpogeSpecialises P.x y →
      AlpogeExceptional (e g (Module.finrank ℚ F)) (y ∘ T) ∨
        Height.logHeight y / (Module.finrank ℚ F : ℝ) ≤
          (A g : ℝ) * P.truncCount y +
            err g (Module.finrank ℚ F) (Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `DivisorialModels.IsDivisorialForm` (`BombieriLangHeights.lean` line 156). -/
def AlpogeIsDivisorialForm (P : AlpogeAbcPair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
    AlpogeIsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.logJacobian u ≠ 0 ∧
      f / (P.x b ^ k * P.logJacobian u ^ m) ∈ O ∧
      ((∃ j, O.valuation (MvPolynomial.aeval (fun i => P.x i / P.x b) (P.g j)) = 1) →
        ∀ l, O.valuation (u l) = 1)

/-- Verbatim `DivisorialModels.LangVojtaWith` (`BombieriLangHeights.lean` line 163). -/
def AlpogeLangVojtaWith (G : ℕ → ℕ) : Prop :=
  AlpogeLangBound (fun _ P m f => ∀ i, AlpogeIsDivisorialForm P m 0 (f i))
    G (fun g _ => G g) (fun g d L => (G (g + d) : ℝ) * (1 + L))

/-- Positive-weight (`0 < m`) slice of `AlpogeLangVojtaWith G`. -/
def AlpogeLangVojtaPosWeightWith (G : ℕ → ℕ) : Prop :=
  AlpogeLangBound (fun _ P m f => 0 < m ∧ ∀ i, AlpogeIsDivisorialForm P m 0 (f i))
    G (fun g _ => G g) (fun g d L => (G (g + d) : ℝ) * (1 + L))

/-- Dimension-`1` (curve, `P.n = 1`) slice of `AlpogeLangVojtaWith G` across **all** weights `m : ℕ`. -/
def AlpogeLangVojtaCurveWith (G : ℕ → ℕ) : Prop :=
  AlpogeLangBound (fun _ P m f => P.n = 1 ∧ ∀ i, AlpogeIsDivisorialForm P m 0 (f i))
    G (fun g _ => G g) (fun g d L => (G (g + d) : ℝ) * (1 + L))

/-- Verbatim `HeightTransfer.Site` (`BombieriLangHeights.lean` line 176). -/
structure AlpogeSite (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Module.Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] AlpogeSite.field AlpogeSite.charZero

namespace AlpogeSite

/-- Verbatim `Site.Size` (`BombieriLangHeights.lean` line 193). -/
def Size {M : ℕ} (X : AlpogeSite M) (g : ℕ) : Prop :=
  ∀ b, AlpogeAlgOfSize g (X.x ∘ X.T) (X.x b)

/-- Verbatim `Site.volume` (`BombieriLangHeights.lean` line 195). -/
noncomputable def volume {M : ℕ} (X : AlpogeSite M) (u : Fin X.n → X.K) : X.K :=
  (Matrix.of fun i j => X.D j (u i) / u i).det

/-- Verbatim `Site.IsSection` (`BombieriLangHeights.lean` line 197). -/
def IsSection {M r : ℕ} (X : AlpogeSite M)
    (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)),
    AlpogeIsDivisorial ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.volume u ≠ 0 ∧
      f / (X.x b ^ k * X.volume u ^ m) ∈ O ∧
      ((∃ j, O.valuation (MvPolynomial.aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1)

end AlpogeSite

/-- Verbatim `HeightTransfer.count` (`BombieriLangHeights.lean` line 202). -/
noncomputable def alpogeCount {M r : ℕ}
    (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
    {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (MvPolynomial.aeval y (B j)) <
        v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

/-- Verbatim `HeightTransfer.Data` (`BombieriLangHeights.lean` line 207). -/
def AlpogeData {M r : ℕ} (g : ℕ)
    (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧
  (∀ j, (B j).IsHomogeneous (e j) ∧ AlpogeBounded g (B j)) ∧
  ∀ i, AlpogeBounded g (p i)

/-- Verbatim `Hyperbolic.Log.OffBoundary` (`BombieriLangHeights.lean` line 257). -/
def AlpogeOffBoundary {k K : Type} [Field k] [Field K] [Algebra k K] {N s : ℕ}
    (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) →
    ∃ l, 1 ≤ O.valuation (MvPolynomial.aeval x (g l) / x b ^ d)

/-- Verbatim `Hyperbolic.Log.IsLogOn` (`BombieriLangHeights.lean` line 260). -/
def AlpogeIsLogOn {k K : Type} [Field k] [Field K] [Algebra k K] {N s : ℕ}
    (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) {p m : ℕ} (ω : AlpogePluriForm k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K),
    (∀ a, c a ∈ O) ∧
    (∀ a e i, z a e i ≠ 0 ∧ (AlpogeOffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) •
      (PiTensorProduct.tprod K (fun e => alpogeWedgeD k p (z a e)) : AlpogePluriForm k K p m)

/-- Verbatim `Hyperbolic.Log.IsLogGeneralType` (`BombieriLangHeights.lean` line 265). -/
def AlpogeIsLogGeneralType {k K : Type} [Field k] [Field K] [Algebra k K] {N s : ℕ}
    (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop :=
  AlpogeHasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → AlpogePluriForm k K n m),
    AlpogeIndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      AlpogeIsLogOn g d x O (ω i)

/-- Verbatim `Brody.boundary` (`BombieriLangHeights.lean` line 291). -/
noncomputable def alpogeBrodyBoundary {M r : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (alpogeBrodyValue θ y (B j)) <
        v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

/-- Verbatim `ProjectiveHeights.LevelWith` (`BombieriLangHeights.lean` line 311). -/
def AlpogeProjectiveLevelWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
      (X : AlpogeSite M) (f : Fin (X.n + 1) → X.K),
    AlpogeData g B e ![] → X.Size g → 0 < m → m ≤ g →
    (∃ j, MvPolynomial.aeval X.x (B j) ≠ 0) →
    (∀ i, X.IsSection B m 0 (f i)) →
    (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
      AlpogeSpecialises X.x y →
      AlpogeExceptional (G g) (y ∘ X.T) ∨
        Height.logHeight y ≤ (G g : ℝ) * alpogeCount B e y +
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `ProjectiveHeights.GeneralWith` (`BombieriLangHeights.lean` line 316). -/
def AlpogeProjectiveGeneralWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ) (X : AlpogeSite M), M ≤ g → X.Size g → AlpogeIsGeneralType ℚ X.K X.n →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
      AlpogeSpecialises X.x y →
      AlpogeExceptional (G g) (y ∘ X.T) ∨
        Height.logHeight y ≤
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `ProjectiveHeights.SpecialWith` (`BombieriLangHeights.lean` line 320). -/
def AlpogeProjectiveSpecialWith (G : ℕ → ℕ) : Prop :=
  ∀ g M : ℕ, M ≤ g →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
      Height.logHeight y ≤
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) ∨
        ∃ X : AlpogeSite M, 0 < X.n ∧ X.Size (G g) ∧ AlpogeSpecialises X.x y ∧
          (∀ ρ, AlpogeBounded g ρ → MvPolynomial.aeval y ρ = 0 → MvPolynomial.aeval X.x ρ = 0) ∧
          ¬ AlpogeIsGeneralType ℚ X.K X.n

/-- Verbatim `ProjectiveHeights.Level`, `General`, `Special` (`BombieriLangHeights.lean` lines 330–334). -/
def AlpogeProjectiveLevel : Prop := AlpogeProjectiveLevelWith (fun g => ack 19 (g + 5))
def AlpogeProjectiveGeneral : Prop := AlpogeProjectiveGeneralWith (fun g => ack 19 (g + 5))
def AlpogeProjectiveSpecial : Prop := AlpogeProjectiveSpecialWith (fun g => ack 21 (g + 5))

/-- Verbatim `LogarithmicHeights.LogGeneral` (`BombieriLangHeights.lean` line 351). -/
def AlpogeLogGeneral {M r : ℕ} (X : AlpogeSite M)
    (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  AlpogeIsLogGeneralType (fun j => MvPolynomial.map (algebraMap ℤ ℚ) (B j)) e X.x X.n

/-- Verbatim `LogarithmicHeights.GeneralWith` (`BombieriLangHeights.lean` line 356). -/
def AlpogeLogGeneralWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : AlpogeSite M),
    AlpogeData g B (fun _ => e) ![] → X.Size g →
    (∃ j, MvPolynomial.aeval X.x (B j) ≠ 0) → AlpogeLogGeneral X B e →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
      AlpogeSpecialises X.x y →
      AlpogeExceptional (G g) (y ∘ X.T) ∨
        Height.logHeight y ≤ (G g : ℝ) * alpogeCount B (fun _ => e) y +
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `LogarithmicHeights.SpecialWith` (`BombieriLangHeights.lean` line 361). -/
def AlpogeLogSpecialWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ),
    AlpogeData g B (fun _ => e) ![] →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
      y 0 = 1 → (∃ j, MvPolynomial.aeval y (B j) ≠ 0) →
      Height.logHeight y ≤ (G g : ℝ) * alpogeCount B (fun _ => e) y +
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) ∨
        ∃ X : AlpogeSite M, 0 < X.n ∧ X.Size (G g) ∧ AlpogeSpecialises X.x y ∧
          (∀ ρ, AlpogeBounded g ρ → MvPolynomial.aeval y ρ = 0 → MvPolynomial.aeval X.x ρ = 0) ∧
          ¬ AlpogeLogGeneral X B e

/-- Verbatim `LogarithmicHeights.HyperbolicWith` (`BombieriLangHeights.lean` line 367). -/
def AlpogeLogHyperbolicWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
      (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
      (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
    M + r ≤ g →
    (∀ i, AlpogeBrodyIsForm g (a i) (E i)) →
    (∀ j, AlpogeBrodyIsForm g e (B j)) →
    AlpogeBrodyIsForm t a' h →
    ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
      AlpogeExceptional g ![(θ : F)] →
      AlpogeHyperbolicModulo (alpogeBrodyCone (σ θ) E B)
        {x | alpogeBrodyValue (σ θ) x h = 0} →
      ∀ y ∈ alpogeBrodyCone (θ : F) E B, alpogeBrodyValue (θ : F) y h ≠ 0 →
        Height.logHeight y ≤
          (G g : ℝ) * alpogeBrodyBoundary (θ : F) B (fun _ => e) y +
            (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `LogarithmicHeights.General`, `Special`, `Hyperbolic` (`BombieriLangHeights.lean` lines 375–379). -/
def AlpogeLogGeneralClause : Prop := AlpogeLogGeneralWith (fun g => ack 19 (g + 5))
def AlpogeLogSpecialClause : Prop := AlpogeLogSpecialWith (fun g => ack 21 (g + 5))
def AlpogeLogHyperbolicClause : Prop := AlpogeLogHyperbolicWith (fun g => ack 21 (g + 5))

/-- Verbatim `BombieriLangHeights.LogFormsAreDivisorial` (`BombieriLangHeights.lean` line 419). -/
def AlpogeLogFormsAreDivisorial : Prop :=
  ∀ (P : AlpogeAbcPair) (m k : ℕ) (f : P.K),
    P.IsLogForm m k f → AlpogeIsDivisorialForm P m k f

/-- Verbatim `BombieriLangHeights.WithForms` (`BombieriLangHeights.lean` line 422). -/
def AlpogeWithForms : Prop :=
  AlpogeLangVojtaWith (fun g => ack 17 (g + 5)) ∧ AlpogeLogFormsAreDivisorial

/-- Verbatim `BombieriLangHeights.FromEquations` (`BombieriLangHeights.lean` line 425). -/
def AlpogeFromEquations : Prop :=
  AlpogeProjectiveLevel ∧ AlpogeProjectiveGeneral ∧ AlpogeProjectiveSpecial ∧
  AlpogeProjectiveHyperbolic ∧
  AlpogeLogGeneralClause ∧ AlpogeLogSpecialClause ∧ AlpogeLogHyperbolicClause

/-- Verbatim `BombieriLangHeights.Statement` (`BombieriLangHeights.lean` line 429). -/
def AlpogeBombieriLangHeightsStatement : Prop :=
  AlpogeWithForms ∧ AlpogeFromEquations ∧ AlpogeExplicitlyComputed

/-- **Exact Non-Weakening 3-to-2 Collapse of `BombieriLangHeights.Statement`**:
`AlpogeExplicitlyComputed` (`SearchHeights.HyperbolicAlgorithm`) is unconditionally redundant
given `AlpogeFromEquations`. -/
theorem bombieriLangHeightsStatement_iff_two_clauses :
    AlpogeBombieriLangHeightsStatement ↔ AlpogeWithForms ∧ AlpogeFromEquations := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro ⟨hWF, hFE⟩
    exact ⟨hWF, hFE, projectiveHyperbolic_imp_explicitlyComputed hFE.2.2.2.1⟩

/-! ## 2. Exact `AbcStatement.Pair → HeightTransfer.Site` dual-derivation construction -/

private theorem isAlgebraic_inv_of_isAlgebraic {L E : Type} [Field L] [Field E] [Algebra L E]
    {z : E} (hz_alg : IsAlgebraic L z) : IsAlgebraic L z⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    rw [inv_zero]
    exact isAlgebraic_zero
  · rcases hz_alg with ⟨p, hp_ne, hp_eval⟩
    let d : ℕ := p.natDegree
    let q : Polynomial L :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (p.coeff i)
    refine ⟨q, ?_, ?_⟩
    · intro hq0
      have hc0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
      dsimp [q] at hc0
      rw [Polynomial.finsetSum_coeff] at hc0
      simp_rw [Polynomial.coeff_monomial] at hc0
      have hsum : (∑ i ∈ Finset.range (d + 1), if d - i = 0 then p.coeff i else 0) =
          p.coeff d := by
        rw [Finset.sum_range_succ, Nat.sub_self]
        simp only [↓reduceIte]
        have hzero : (∑ i ∈ Finset.range d, if d - i = 0 then p.coeff i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i < d := Finset.mem_range.mp hi
          have hsub_ne : d - i ≠ 0 := by omega
          simp [hsub_ne]
        rw [hzero, zero_add]
      rw [hsum] at hc0
      exact (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hc0
    · have hmul : z ^ d * Polynomial.aeval z⁻¹ q = Polynomial.aeval z p := by
        dsimp [q]
        rw [map_sum, Finset.mul_sum, Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.aeval_monomial]
        have hpow : z ^ d * (z⁻¹) ^ (d - i) = z ^ i := by
          have hpow_split : z ^ d = z ^ i * z ^ (d - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          rw [hpow_split, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
        calc z ^ d * (algebraMap L E (p.coeff i) * (z⁻¹) ^ (d - i))
            = algebraMap L E (p.coeff i) * (z ^ d * (z⁻¹) ^ (d - i)) := by ring
          _ = algebraMap L E (p.coeff i) * z ^ i := by rw [hpow]
          _ = p.coeff i • z ^ i := (Algebra.smul_def (p.coeff i) (z ^ i)).symm
      rw [hp_eval] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d hz)

private theorem isAlgebraic_of_algOfSize {n g : ℕ} {K : Type} [Field K] [CharZero K]
    {u : Fin n → K} (hind : AlgebraicIndependent ℚ u)
    {x : K} (halg : AlpogeAlgOfSize g u x) :
    IsAlgebraic ↥(Algebra.adjoin ℚ (Set.range u)) x := by
  let A₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range u)
  rcases halg with ⟨H, hH_ne, _, hH_eval⟩
  let H_Q : MvPolynomial (Option (Fin n)) ℚ := MvPolynomial.map (algebraMap ℤ ℚ) H
  have hHQ_ne : H_Q ≠ 0 := by
    intro h0
    apply hH_ne
    exact MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      (by simpa [H_Q] using h0)
  let Q_poly : Polynomial (MvPolynomial (Fin n) ℚ) :=
    MvPolynomial.optionEquivLeft ℚ (Fin n) H_Q
  have hQ_ne : Q_poly ≠ 0 := by
    intro h0
    exact hHQ_ne ((MvPolynomial.optionEquivLeft ℚ (Fin n)).injective
      (h0.trans (map_zero (MvPolynomial.optionEquivLeft ℚ (Fin n))).symm))
  let u_A₀ : Fin n → ↥A₀ := fun i => ⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ_u : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ↥A₀ := MvPolynomial.aeval u_A₀
  have hcoe_φ : ∀ r : MvPolynomial (Fin n) ℚ, (φ_u r : K) = MvPolynomial.aeval u r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [φ_u]
    | add a b ha hb =>
        rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
    | mul_X a i ha =>
        rw [map_mul, map_mul, Subalgebra.coe_mul, ha]
        dsimp [φ_u, u_A₀]
        simp
  have hφ_inj : Function.Injective φ_u := by
    intro p₁ p₂ hp
    have hpK : MvPolynomial.aeval u p₁ = MvPolynomial.aeval u p₂ := by
      rw [← hcoe_φ p₁, ← hcoe_φ p₂, hp]
    exact hind hpK
  let P_x : Polynomial ↥A₀ := Q_poly.map φ_u.toRingHom
  refine ⟨P_x, ?_, ?_⟩
  · intro hP0
    apply hQ_ne
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    have hk : P_x.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp [P_x] at hk
    rw [Polynomial.coeff_map] at hk
    exact hφ_inj (hk.trans (map_zero φ_u).symm)
  · have heval_eq : ∀ R : MvPolynomial (Option (Fin n)) ℚ,
        Polynomial.aeval x
          ((MvPolynomial.optionEquivLeft ℚ (Fin n) R).map (φ_u : MvPolynomial (Fin n) ℚ →+* ↥A₀)) =
        MvPolynomial.aeval (fun o : Option (Fin n) => o.elim x u) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
          rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C,
              Polynomial.aeval_C, MvPolynomial.aeval_C]
          simp [φ_u]
      | add a b ha hb =>
          rw [map_add, Polynomial.map_add, map_add, map_add, ha, hb]
      | mul_X a o ha =>
          cases o with
          | none =>
              rw [map_mul, Polynomial.map_mul, map_mul, map_mul, ha,
                  MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X,
                  Polynomial.aeval_X, MvPolynomial.aeval_X]
              rfl
          | some i =>
              rw [map_mul, Polynomial.map_mul, map_mul, map_mul, ha,
                  MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C,
                  Polynomial.aeval_C, MvPolynomial.aeval_X]
              dsimp [φ_u, u_A₀]
              simp
    change Polynomial.aeval x
        ((MvPolynomial.optionEquivLeft ℚ (Fin n) H_Q).map (φ_u : MvPolynomial (Fin n) ℚ →+* ↥A₀)) = 0
    rw [heval_eq H_Q]
    have hmap_eval : ∀ R : MvPolynomial (Option (Fin n)) ℤ,
        MvPolynomial.aeval (fun o : Option (Fin n) => o.elim x u)
          (MvPolynomial.map (algebraMap ℤ ℚ) R) =
        MvPolynomial.aeval (fun o : Option (Fin n) => o.elim x u) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C z => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a o ha => rw [map_mul, map_mul, map_mul, ha, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    change MvPolynomial.aeval (fun o : Option (Fin n) => o.elim x u)
      (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0
    rw [hmap_eval H, hH_eval]

/-- **`AlpogePairBounded` Implies `IsTranscendenceBasis`**:
if `(P : AlpogeAbcPair)` and `T : Fin P.n → Fin (P.M + 1)` satisfy `AlpogePairBounded g P T`,
then `P.x ∘ T` is a transcendence basis of `P.K / ℚ`. -/
theorem pairBounded_isTranscendenceBasis {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hPair.2.1, ?_⟩
  let A₀ : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range (P.x ∘ T))
  let L₀ : IntermediateField ℚ P.K := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hL₀_frac : ∀ w ∈ L₀, ∃ a b : ↥A₀, b ≠ 0 ∧ (b : P.K) * w = (a : P.K) := by
    let F_frac : IntermediateField ℚ P.K :=
      { carrier := {w : P.K | ∃ a b : ↥A₀, b ≠ 0 ∧ (b : P.K) * w = (a : P.K)}
        add_mem' := by
          rintro w₁ w₂ ⟨a₁, b₁, hb₁, hw₁⟩ ⟨a₂, b₂, hb₂, hw₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          calc ((b₁ : P.K) * (b₂ : P.K)) * (w₁ + w₂)
              = ((b₁ : P.K) * w₁) * (b₂ : P.K) + ((b₂ : P.K) * w₂) * (b₁ : P.K) := by ring
            _ = (a₁ : P.K) * (b₂ : P.K) + (a₂ : P.K) * (b₁ : P.K) := by rw [hw₁, hw₂]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro w₁ w₂ ⟨a₁, b₁, hb₁, hw₁⟩ ⟨a₂, b₂, hb₂, hw₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          calc ((b₁ : P.K) * (b₂ : P.K)) * (w₁ * w₂)
              = ((b₁ : P.K) * w₁) * ((b₂ : P.K) * w₂) := by ring
            _ = (a₁ : P.K) * (a₂ : P.K) := by rw [hw₁, hw₂]
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro w ⟨a, b, hb, hw⟩
          by_cases hw0 : w = 0
          · subst hw0
            exact ⟨0, 1, one_ne_zero, by simp⟩
          · have ha_ne : a ≠ 0 := by
              intro ha0
              have hbK : (b : P.K) ≠ 0 := fun h => hb (Subtype.ext h)
              rw [ha0] at hw
              exact mul_ne_zero hbK hw0 hw
            refine ⟨b, a, ha_ne, ?_⟩
            calc (a : P.K) * w⁻¹ = ((b : P.K) * w) * w⁻¹ := by rw [hw]
              _ = (b : P.K) * (w * w⁻¹) := by ring
              _ = (b : P.K) := by rw [mul_inv_cancel₀ hw0, mul_one]
        algebraMap_mem' := fun q => ⟨algebraMap ℚ ↥A₀ q, 1, one_ne_zero, by simp⟩ }
    have hle : L₀ ≤ F_frac := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro u hu
      exact ⟨⟨u, Algebra.subset_adjoin hu⟩, 1, one_ne_zero, by simp⟩
    exact fun w hw => hle hw
  have hA₀_le_L₀ : ∀ a : ↥A₀, (a : P.K) ∈ L₀ := by
    have hsub : A₀ ≤ L₀.toSubalgebra :=
      Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin ℚ _ hy
    exact fun a => hsub a.2
  have hxb_L₀ : ∀ b : Fin (P.M + 1), IsIntegral ↥L₀ (P.x b) := by
    intro b
    rw [← isAlgebraic_iff_isIntegral]
    obtain ⟨q, hq_ne, hq_eval⟩ := isAlgebraic_of_algOfSize hPair.2.1 (hPair.2.2.1 b)
    let ι : ↥A₀ →+* ↥L₀ :=
      { toFun := fun a => ⟨(a : P.K), hA₀_le_L₀ a⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι := fun a₁ a₂ h =>
      Subtype.ext (congrArg (fun y : ↥L₀ => (y : P.K)) h)
    refine ⟨q.map ι, ?_, ?_⟩
    · intro h0
      apply hq_ne
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      have hk : (q.map ι).coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hk
      exact hι_inj (hk.trans (map_zero ι).symm)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hq_eval
  have halg_L₀_K : ∀ z : P.K, IsIntegral ↥L₀ z := by
    let E_alg : IntermediateField ℚ P.K :=
      { carrier := {z : P.K | IsIntegral ↥L₀ z}
        add_mem' := fun ha hb => ha.add hb
        zero_mem' := isIntegral_zero
        mul_mem' := fun ha hb => ha.mul hb
        one_mem' := isIntegral_one
        inv_mem' := fun {z} hz =>
          isAlgebraic_iff_isIntegral.mp
            (isAlgebraic_inv_of_isAlgebraic (isAlgebraic_iff_isIntegral.mpr hz))
        algebraMap_mem' := fun q => by
          have hq : algebraMap ℚ P.K q = algebraMap ↥L₀ P.K (algebraMap ℚ ↥L₀ q) := rfl
          rw [hq]
          exact isIntegral_algebraMap }
    have htop : (⊤ : IntermediateField ℚ P.K) ≤ E_alg := by
      rw [← P.adjoin_x, IntermediateField.adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      exact hxb_L₀ b
    exact fun z => htop IntermediateField.mem_top
  refine ⟨fun z => ?_⟩
  obtain ⟨p, hp_ne, hp_eval⟩ := isAlgebraic_iff_isIntegral.mpr (halg_L₀_K z)
  let d : ℕ := p.natDegree
  choose num den hden_ne hmul_eq using fun i : ℕ => hL₀_frac (p.coeff i : P.K) (p.coeff i).2
  let D_all : ↥A₀ := ∏ j ∈ Finset.range (d + 1), den j
  have hD_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let qA : Polynomial ↥A₀ :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.monomial i (num i * ∏ j ∈ (Finset.range (d + 1)).erase i, den j)
  have hcoeff_eq : ∀ i ∈ Finset.range (d + 1),
      ((qA.coeff i : ↥A₀) : P.K) = (D_all : P.K) * (p.coeff i : P.K) := by
    intro i hi
    dsimp [qA]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) i]
    simp only [hi, ↓reduceIte]
    have hprod_split : (D_all : P.K) =
        (den i : P.K) * ((∏ j ∈ (Finset.range (d + 1)).erase i, den j : ↥A₀) : P.K) := by
      dsimp [D_all]
      rw [← Finset.mul_prod_erase (Finset.range (d + 1)) den hi]
      push_cast
      rfl
    rw [hprod_split]
    push_cast
    calc ((num i : P.K) * (∏ x ∈ (Finset.range (d + 1)).erase i, (den x : P.K)))
        = ((den i : P.K) * (p.coeff i : P.K)) *
            (∏ x ∈ (Finset.range (d + 1)).erase i, (den x : P.K)) := by rw [hmul_eq i]
      _ = (den i : P.K) * (∏ x ∈ (Finset.range (d + 1)).erase i, (den x : P.K)) *
            (p.coeff i : P.K) := by ring
  refine ⟨qA, ?_, ?_⟩
  · intro hq0
    have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have hc : ((qA.coeff d : ↥A₀) : P.K) = 0 := by rw [hq0, Polynomial.coeff_zero]; rfl
    rw [hcoeff_eq d hd_mem] at hc
    have hDK : (D_all : P.K) ≠ 0 := fun h => hD_ne (Subtype.ext h)
    have hlead : (p.coeff d : P.K) ≠ 0 := fun h =>
      (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (Subtype.ext h)
    exact mul_ne_zero hDK hlead hc
  · have haeval_qA : Polynomial.aeval z qA = (D_all : P.K) * Polynomial.aeval z p := by
      have hdeg_qA : qA.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact le_trans (Polynomial.natDegree_monomial_le _)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_qA),
          Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      change ((qA.coeff i : ↥A₀) : P.K) * z ^ i =
        (D_all : P.K) * ((p.coeff i : P.K) * z ^ i)
      rw [hcoeff_eq i hi, mul_assoc]
    rw [haeval_qA, hp_eval, mul_zero]

private theorem derivation_pow_apply {K : Type} [Field K] [Algebra ℚ K]
    (δ : Derivation ℚ K K) (z : K) :
    ∀ k : ℕ, δ (z ^ k) = (k : K) * z ^ (k - 1) * δ z
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, δ.leibniz, derivation_pow_apply δ z (k + 1)]
      have hsub1 : (k + 1) - 1 = k := rfl
      have hsub2 : (k + 2) - 1 = k + 1 := rfl
      rw [hsub1, hsub2, pow_succ]
      push_cast
      ring

private theorem derivation_eq_zero_of_transcendenceBasis {n : ℕ} {K : Type}
    [Field K] [CharZero K] {u : Fin n → K} (hbasis : IsTranscendenceBasis ℚ u)
    (δ : Derivation ℚ K K) (hu : ∀ j : Fin n, δ (u j) = 0) :
    δ = 0 := by
  let L₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range u)
  have hL₀_zero : ∀ w ∈ L₀, δ w = 0 := by
    let F_ker : IntermediateField ℚ K :=
      { carrier := {w : K | δ w = 0}
        add_mem' := fun {a b} ha hb => by change δ (a + b) = 0; rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero δ
        mul_mem' := fun {a b} ha hb => by
          change δ (a * b) = 0
          rw [δ.leibniz]
          change a * δ b + b * δ a = 0
          rw [ha, hb, mul_zero, mul_zero, add_zero]
        one_mem' := δ.map_one_eq_zero
        inv_mem' := fun {a} ha => by
          change δ a⁻¹ = 0
          by_cases ha0 : a = 0
          · subst ha0; simp
          · have h1 : δ (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha0, δ.map_one_eq_zero]
            rw [δ.leibniz] at h1
            change a * δ a⁻¹ + a⁻¹ * δ a = 0 at h1
            rw [ha, mul_zero, add_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left ha0
        algebraMap_mem' := fun q => δ.map_algebraMap q }
    have hle : L₀ ≤ F_ker := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hu j
    exact fun w hw => hle hw
  have halg_A₀ : Algebra.IsAlgebraic ↥(Algebra.adjoin ℚ (Set.range u)) K :=
    (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hbasis).2
  have halg_L₀ : ∀ z : K, IsIntegral ↥L₀ z := by
    intro z
    rw [← isAlgebraic_iff_isIntegral]
    obtain ⟨q, hq_ne, hq_eval⟩ := halg_A₀.isAlgebraic z
    have hsub : Algebra.adjoin ℚ (Set.range u) ≤ L₀.toSubalgebra :=
      Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin ℚ _ hy
    let ι : ↥(Algebra.adjoin ℚ (Set.range u)) →+* ↥L₀ :=
      { toFun := fun a => ⟨(a : K), hsub a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι := fun a₁ a₂ h =>
      Subtype.ext (congrArg (fun y : ↥L₀ => (y : K)) h)
    refine ⟨q.map ι, ?_, ?_⟩
    · intro h0
      apply hq_ne
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      have hk : (q.map ι).coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hk
      exact hι_inj (hk.trans (map_zero ι).symm)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hq_eval
  have hpoly_der : ∀ (z : K) (p : Polynomial ↥L₀),
      δ (Polynomial.aeval z p) = Polynomial.aeval z (Polynomial.derivative p) * δ z := by
    intro z p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, Polynomial.derivative_add, map_add, hp₁, hp₂, add_mul]
    | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
        have hc0 : δ (algebraMap ↥L₀ K c) = 0 := hL₀_zero (c : K) c.2
        have hleib : δ (algebraMap ↥L₀ K c * z ^ k) =
            algebraMap ↥L₀ K c * δ (z ^ k) + z ^ k * δ (algebraMap ↥L₀ K c) := by
          simp [smul_eq_mul]
        rw [hleib, hc0, mul_zero, add_zero, derivation_pow_apply δ z k]
        push_cast
        ring
  ext z
  simp only [Derivation.coe_zero, Pi.zero_apply]
  let μ : Polynomial ↥L₀ := minpoly ↥L₀ z
  have hμ_irr : Irreducible μ := minpoly.irreducible (halg_L₀ z)
  have hμ_sep : μ.Separable := hμ_irr.separable
  have hμ_eval : Polynomial.aeval z μ = 0 := minpoly.aeval ↥L₀ z
  have hder_ne : Polynomial.aeval z (Polynomial.derivative μ) ≠ 0 :=
    hμ_sep.aeval_derivative_ne_zero hμ_eval
  have hzero : Polynomial.aeval z (Polynomial.derivative μ) * δ z = 0 := by
    rw [← hpoly_der z μ, hμ_eval, map_zero]
  exact (mul_eq_zero.mp hzero).resolve_left hder_ne

/-- The `P.n × P.n` coordinate-derivation matrix `A_{j, k} = P.der k (P.x (T j))`. -/
noncomputable def pairCoordMatrix (P : AlpogeAbcPair) (T : Fin P.n → Fin (P.M + 1)) :
    Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun j k => (P.der k) (P.x (T j))

/-- Under `AlpogePairBounded g P T`, `pairCoordMatrix P T` has nonzero determinant. -/
theorem pairCoordMatrix_det_ne_zero {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) :
    (pairCoordMatrix P T).det ≠ 0 := by
  have hbasis := pairBounded_isTranscendenceBasis hPair
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  let δ : Derivation ℚ P.K P.K := ∑ k : Fin P.n, v k • P.der k
  have hδ_T : ∀ j : Fin P.n, δ (P.x (T j)) = 0 := by
    intro j
    have hj : (pairCoordMatrix P T).mulVec v j = 0 := by rw [hv_mul]; rfl
    dsimp [δ, pairCoordMatrix, Matrix.mulVec, dotProduct] at hj ⊢
    simpa [mul_comm] using hj
  have hδ0 : δ = 0 := derivation_eq_zero_of_transcendenceBasis hbasis δ hδ_T
  have hrepr : P.der.repr δ = 0 := by rw [hδ0, map_zero]
  apply hv_ne
  ext k
  have hk : (P.der.repr δ) k = v k := by
    dsimp [δ]
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ k v]
    simp
  rw [← hk, hrepr]
  rfl

/-- Explicit dual `Derivation` basis on `P.K` constructed from `AlpogePairBounded g P T`. -/
noncomputable def dualDerivationBasis {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) :
    Module.Basis (Fin P.n) P.K (Derivation ℚ P.K P.K) := by
  let A := pairCoordMatrix P T
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (pairCoordMatrix_det_ne_zero hPair)
  let B := A⁻¹
  let matEquiv : (Fin P.n → P.K) ≃ₗ[P.K] (Fin P.n → P.K) :=
    { toFun := fun c => B.mulVec c
      map_add' := fun u v => Matrix.mulVec_add B u v
      map_smul' := fun c v => by simp [Matrix.mulVec_smul]
      invFun := fun v => A.mulVec v
      left_inv := fun c => by
        dsimp [B]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp [B]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec] }
  exact (Pi.basisFun P.K (Fin P.n)).map (matEquiv.trans P.der.equivFun.symm)

private theorem dualDerivationBasis_eq_sum {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) (i : Fin P.n) :
    dualDerivationBasis hPair i =
      ∑ k : Fin P.n, (pairCoordMatrix P T)⁻¹ k i • P.der k := by
  unfold dualDerivationBasis
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  change P.der.equivFun.symm ((pairCoordMatrix P T)⁻¹.mulVec (Pi.single i 1)) = _
  rw [P.der.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  dsimp [Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

private theorem derivation_finset_sum_apply {K : Type} [Field K] [Algebra ℚ K] {ι : Type}
    (S : Finset ι) (c : ι → K) (D_fam : ι → Derivation ℚ K K) (z : K) :
    (∑ k ∈ S, c k • D_fam k) z = ∑ k ∈ S, c k * D_fam k z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      change c k * D_fam k z + (∑ l ∈ S, c l • D_fam l) z = _
      rw [ih]

/-- **Explicit `AlpogeAbcPair → AlpogeSite` Construction under `AlpogePairBounded`**:
turns any `(P, T)` satisfying `AlpogePairBounded g P T` into an `AlpogeSite P.M`. -/
@[reducible] noncomputable def siteOfPairBounded {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) :
    AlpogeSite P.M where
  K := P.K
  n := P.n
  x := P.x
  T := T
  D := dualDerivationBasis hPair
  one := P.x_zero
  top := P.adjoin_x
  basis := pairBounded_isTranscendenceBasis hPair
  dual := by
    intro i j
    rw [dualDerivationBasis_eq_sum]
    have hA_unit : IsUnit (pairCoordMatrix P T).det :=
      isUnit_iff_ne_zero.mpr (pairCoordMatrix_det_ne_zero hPair)
    have hmul : ((pairCoordMatrix P T) * (pairCoordMatrix P T)⁻¹) j i =
        (1 : Matrix (Fin P.n) (Fin P.n) P.K) j i := by
      rw [Matrix.mul_nonsing_inv _ hA_unit]
    rw [Matrix.mul_apply] at hmul
    rw [derivation_finset_sum_apply]
    have hcomm : (∑ k : Fin P.n, (pairCoordMatrix P T)⁻¹ k i * (P.der k) (P.x (T j))) =
        ∑ k : Fin P.n, (pairCoordMatrix P T) j k * (pairCoordMatrix P T)⁻¹ k i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [pairCoordMatrix]
      ring
    rw [hcomm, hmul, Matrix.one_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := fun h => hji h.symm
      simp [hji, hij]

/-- Exact logarithmic Jacobian determinant scaling between `siteOfPairBounded` and `P.logJacobian`. -/
theorem siteOfPairBounded_volume_eq_logJacobian_mul {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T)
    (u : Fin P.n → P.K) :
    (siteOfPairBounded hPair).volume u =
      P.logJacobian u * (pairCoordMatrix P T)⁻¹.det := by
  unfold AlpogeSite.volume AlpogeAbcPair.logJacobian
  rw [← Matrix.det_mul]
  congr 1
  ext l i
  dsimp [siteOfPairBounded, Matrix.mul_apply]
  rw [dualDerivationBasis_eq_sum, derivation_finset_sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Nonvanishing of `(pairCoordMatrix P T)⁻¹.det` under `AlpogePairBounded`. -/
theorem pairCoordMatrix_inv_det_ne_zero {g : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T) :
    (pairCoordMatrix P T)⁻¹.det ≠ 0 := by
  have hA_unit : IsUnit (pairCoordMatrix P T).det :=
    isUnit_iff_ne_zero.mpr (pairCoordMatrix_det_ne_zero hPair)
  intro h0
  have h1 : ((pairCoordMatrix P T) * (pairCoordMatrix P T)⁻¹).det = 1 := by
    rw [Matrix.mul_nonsing_inv _ hA_unit, Matrix.det_one]
  rw [Matrix.det_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Exact divisorial-to-section transfer from `AlpogeAbcPair` to `siteOfPairBounded`. -/
theorem isSection_siteOfPairBounded_of_isDivisorialForm {g m : ℕ} {P : AlpogeAbcPair}
    {T : Fin P.n → Fin (P.M + 1)} (hPair : AlpogePairBounded g P T)
    {f : P.K} (hf : AlpogeIsDivisorialForm P m 0 f) :
    (siteOfPairBounded hPair).IsSection P.g m 0
      (((pairCoordMatrix P T)⁻¹.det) ^ m * f) := by
  intro O b hDiv _ hChart
  obtain ⟨u, hu_ne, hu_mem, hu_unit⟩ := hf O b hDiv hChart
  have hinv_ne : (pairCoordMatrix P T)⁻¹.det ≠ 0 := pairCoordMatrix_inv_det_ne_zero hPair
  refine ⟨u, ?_, ?_, hu_unit⟩
  · rw [siteOfPairBounded_volume_eq_logJacobian_mul]
    exact mul_ne_zero hu_ne hinv_ne
  · rw [siteOfPairBounded_volume_eq_logJacobian_mul]
    have hq_eq :
        (((pairCoordMatrix P T)⁻¹.det) ^ m * f) /
          ((siteOfPairBounded hPair).x b ^ 0 *
            (P.logJacobian u * (pairCoordMatrix P T)⁻¹.det) ^ m) =
        f / (P.x b ^ 0 * P.logJacobian u ^ m) := by
      change (((pairCoordMatrix P T)⁻¹.det) ^ m * f) /
          (P.x b ^ 0 * (P.logJacobian u * (pairCoordMatrix P T)⁻¹.det) ^ m) =
        f / (P.x b ^ 0 * P.logJacobian u ^ m)
      simp only [pow_zero, one_mul]
      rw [mul_pow, mul_comm (P.logJacobian u ^ m),
        mul_div_mul_left _ _ (pow_ne_zero m hinv_ne)]
    rw [hq_eq]
    exact hu_mem

/-! ## 3. Non-weakening `LevelWith G → LangVojtaWith G` deductions & weight-`0` curve vacuity -/

/-- Unconditional non-negativity of `alpogeCount B e y`. -/
theorem alpogeCount_nonneg {M r : ℕ}
    (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
    {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ alpogeCount B e y := by
  unfold alpogeCount
  refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

/-- **Positive-Weight All-Dimension Deduction (`ProjectiveHeights.LevelWith G → LangVojtaPosWeightWith G`)**:
for **every** growth schedule `G : ℕ → ℕ`, `AlpogeProjectiveLevelWith G` unconditionally implies
the `0 < m` slice of `AlpogeLangVojtaWith G` across **all** dimensions `P.n` (without needing the
`AlpogeQuotOfSize` clause of `AlpogeFormsBounded`). -/
theorem levelWith_imp_langVojtaWith_posWeight {G : ℕ → ℕ}
    (hLevel : AlpogeProjectiveLevelWith G) :
    AlpogeLangVojtaPosWeightWith G := by
  intro g P T m f hForms ⟨hm_pos, hDiv⟩ hInd F _ _ y hSpec
  have hPair : AlpogePairBounded g P T := hForms.1
  let X : AlpogeSite P.M := siteOfPairBounded hPair
  have hData : AlpogeData g P.g P.deg ![] := by
    refine ⟨by have := hPair.1; omega, fun j => ⟨P.homogeneous j, hPair.2.2.2 j⟩, ?_⟩
    intro i
    exact Fin.elim0 i
  have hSize : X.Size g := hPair.2.2.1
  have hm_le : m ≤ g := by
    have := hForms.2.1
    omega
  have hProper : ∃ j, MvPolynomial.aeval X.x (P.g j) ≠ 0 := P.proper
  let c_det : P.K := (pairCoordMatrix P T)⁻¹.det
  have hc_ne : c_det ≠ 0 := pairCoordMatrix_inv_det_ne_zero hPair
  let f' : Fin (X.n + 1) → X.K := fun i => c_det ^ m * f i
  have hSec : ∀ i, X.IsSection P.g m 0 (f' i) := fun i =>
    isSection_siteOfPairBounded_of_isDivisorialForm hPair (hDiv i)
  have hInd' : AlgebraicIndependent ℚ (fun i : Fin X.n => f' i.succ / f' 0) := by
    have hrat_eq : (fun i : Fin P.n => f' i.succ / f' 0) =
        (fun i : Fin P.n => f i.succ / f 0) := by
      ext i
      dsimp [f']
      exact mul_div_mul_left (f i.succ) (f 0) (pow_ne_zero m hc_ne)
    simpa [X, siteOfPairBounded, hrat_eq] using hInd
  rcases hLevel g P.M P.r m P.g P.deg X f' hData hSize hm_pos hm_le hProper hSec hInd' F y hSpec
    with hExc | hBound
  · exact Or.inl hExc
  · right
    have hd_pos_nat : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by exact_mod_cast hd_pos_nat
    have hd_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge1
    have hdiv_le : Height.logHeight y / (Module.finrank ℚ F : ℝ) ≤
        ((G g : ℝ) * alpogeCount P.g P.deg y +
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)) /
          (Module.finrank ℚ F : ℝ) :=
      div_le_div_of_nonneg_right hBound (le_of_lt hd_pos)
    have hsplit :
        ((G g : ℝ) * alpogeCount P.g P.deg y +
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)) /
          (Module.finrank ℚ F : ℝ) =
        (G g : ℝ) * P.truncCount y +
          ((G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)) /
            (Module.finrank ℚ F : ℝ) := by
      unfold AlpogeAbcPair.truncCount alpogeCount
      ring
    have herr_nn : (0 : ℝ) ≤
        (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr F| :=
        Int.one_le_abs (NumberField.discr_ne_zero F)
      have hlog : (0 : ℝ) ≤ Real.log |(NumberField.discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast h1)
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have herr_div_le :
        ((G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)) /
          (Module.finrank ℚ F : ℝ) ≤
        (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
      div_le_self herr_nn hd_ge1
    linarith

/-- **Weight-`0` Curve Integrality Theorem**:
when `P.n = 1` (curves), any `f : P.K` satisfying `AlpogeIsDivisorialForm P 0 0 f` lies in every
`ℚ`-valuation subring of `P.K` and is therefore integral (algebraic) over `ℚ`. -/
theorem isDivisorialForm_zero_weight_dim_one_isIntegral
    {P : AlpogeAbcPair} (hn1 : P.n = 1) {f : P.K}
    (hf : AlpogeIsDivisorialForm P 0 0 f) :
    IsIntegral ℚ f := by
  let sQ : Set P.K := Set.range (algebraMap ℚ P.K)
  have hmem_all : ∀ V : {V : ValuationSubring P.K // sQ ⊆ (V.1 : Set P.K)},
      f ∈ V.1.toSubring := by
    rintro ⟨V, hsV⟩
    by_cases hV_top : V = ⊤
    · subst hV_top
      trivial
    · have hQ_in : ∀ q : ℚ, algebraMap ℚ P.K q ∈ V := fun q => hsV ⟨q, rfl⟩
      have hDiv1 : AlpogeIsDivisorial ℚ P.n V := by
        refine ⟨hQ_in, hV_top, ?_⟩
        have hEmpty : IsEmpty (Fin (P.n - 1)) := ⟨fun ⟨k, hk⟩ => by omega⟩
        refine ⟨fun i => hEmpty.elim i, fun i => hEmpty.elim i, ?_⟩
        intro Q hQ_ne
        have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
          @MvPolynomial.eq_C_of_isEmpty _ _ _ hEmpty Q
        have hc_ne : Q.coeff 0 ≠ 0 := by
          intro hc0
          apply hQ_ne
          rw [hQC, hc0, map_zero]
        rw [hQC, MvPolynomial.aeval_C]
        have hle1 : V.valuation (algebraMap ℚ P.K (Q.coeff 0)) ≤ 1 :=
          (V.valuation_le_one_iff _).mpr (hQ_in (Q.coeff 0))
        have hle_inv : V.valuation (algebraMap ℚ P.K (Q.coeff 0)⁻¹) ≤ 1 :=
          (V.valuation_le_one_iff _).mpr (hQ_in (Q.coeff 0)⁻¹)
        have hprod1 : V.valuation (algebraMap ℚ P.K (Q.coeff 0)) *
            V.valuation (algebraMap ℚ P.K (Q.coeff 0)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, map_one]
        exact le_antisymm hle1 (by
          calc (1 : _) = V.valuation (algebraMap ℚ P.K (Q.coeff 0)) *
                  V.valuation (algebraMap ℚ P.K (Q.coeff 0)⁻¹) := hprod1.symm
            _ ≤ V.valuation (algebraMap ℚ P.K (Q.coeff 0)) * 1 :=
                mul_le_mul_of_nonneg_left hle_inv zero_le
            _ = V.valuation (algebraMap ℚ P.K (Q.coeff 0)) := mul_one _)
      obtain ⟨b₀, _, hb₀_max⟩ :=
        Finset.exists_max_image Finset.univ (fun b : Fin (P.M + 1) => V.valuation (P.x b))
          Finset.univ_nonempty
      have hChart : ∀ i : Fin (P.M + 1), P.x i / P.x b₀ ∈ V := by
        intro i
        rw [← V.valuation_le_one_iff _, map_div₀]
        exact div_le_one_of_le₀ (hb₀_max i (Finset.mem_univ i)) zero_le
      obtain ⟨u, _, hmem, _⟩ := hf V b₀ hDiv1 hChart
      simpa using hmem
  have hiInf : f ∈ (⨅ V : {V : ValuationSubring P.K // sQ ⊆ (V.1 : Set P.K)}, V.1.toSubring) :=
    Subring.mem_iInf.mpr hmem_all
  rw [iInf_valuationSubring_superset] at hiInf
  have hclosure : Subring.closure sQ = (algebraMap ℚ P.K).range :=
    Subring.closure_eq (algebraMap ℚ P.K).range
  rw [hclosure] at hiInf
  -- `hiInf : IsIntegral ↥(algebraMap ℚ P.K).range f`; pull back to `ℚ` via `(algebraMap ℚ P.K).rangeRestrict`:
  rcases hiInf with ⟨p, hp_monic, hp_eval⟩
  let invQ : ↥(algebraMap ℚ P.K).range →+* ℚ :=
    (RingEquiv.ofBijective (algebraMap ℚ P.K).rangeRestrict
      ⟨fun q₁ q₂ h => (algebraMap ℚ P.K).injective (congrArg Subtype.val h),
       RingHom.rangeRestrict_surjective (algebraMap ℚ P.K)⟩).symm.toRingHom
  refine ⟨p.map invQ, hp_monic.map invQ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ P.K).comp invQ = Subring.subtype (algebraMap ℚ P.K).range := by
    ext ⟨y, q, rfl⟩
    change algebraMap ℚ P.K (invQ ⟨algebraMap ℚ P.K q, q, rfl⟩) = algebraMap ℚ P.K q
    congr 1
    exact (RingEquiv.ofBijective (algebraMap ℚ P.K).rangeRestrict _).symm_apply_apply q
  rw [hcomp]
  exact hp_eval

/-- **Weight-`0` Curve Vacuity**:
on any curve (`P.n = 1`), no `f : Fin (P.n + 1) → P.K` can simultaneously satisfy
`∀ i, AlpogeIsDivisorialForm P 0 0 (f i)` and
`AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0)`. -/
theorem not_isDivisorialForm_zero_weight_indep_dim_one
    {P : AlpogeAbcPair} (hn1 : P.n = 1) (f : Fin (P.n + 1) → P.K)
    (hDiv : ∀ i, AlpogeIsDivisorialForm P 0 0 (f i)) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
  intro hInd
  let i₀ : Fin P.n := ⟨0, by omega⟩
  have hint0 : IsIntegral ℚ (f 0) :=
    isDivisorialForm_zero_weight_dim_one_isIntegral hn1 (hDiv 0)
  have hint1 : IsIntegral ℚ (f i₀.succ) :=
    isDivisorialForm_zero_weight_dim_one_isIntegral hn1 (hDiv i₀.succ)
  have halg_rat : IsAlgebraic ℚ (f i₀.succ / f 0) := by
    by_cases hf0 : f 0 = 0
    · rw [hf0, div_zero]
      exact isAlgebraic_zero
    · have hinv0 : IsIntegral ℚ (f 0)⁻¹ :=
        isAlgebraic_iff_isIntegral.mp
          (isAlgebraic_inv_of_isAlgebraic (isAlgebraic_iff_isIntegral.mpr hint0))
      rw [div_eq_mul_inv]
      exact isAlgebraic_iff_isIntegral.mpr (hint1.mul hinv0)
  have hpoly_roundtrip : ∀ r : ℚ[X],
      MvPolynomial.aeval (fun _ : Fin P.n => (Polynomial.X : ℚ[X]))
        (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin P.n) ℚ) r) = r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, hp₁, hp₂]
    | monomial k c =>
        rw [Polynomial.aeval_monomial, map_mul, ← MvPolynomial.C_eq_algebraMap,
            MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, Polynomial.algebraMap_eq,
            Polynomial.C_mul_X_pow_eq_monomial]
  have hpoly_eval_comp : ∀ r : ℚ[X],
      MvPolynomial.aeval (fun i : Fin P.n => f i.succ / f 0)
        (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin P.n) ℚ) r) =
      Polynomial.aeval (f i₀.succ / f 0) r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, map_add, hp₁, hp₂]
    | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            map_mul, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_C,
            map_pow, MvPolynomial.aeval_X]
  obtain ⟨p, hp_ne, hp_eval⟩ := halg_rat
  let Q : MvPolynomial (Fin P.n) ℚ := Polynomial.aeval (MvPolynomial.X i₀) p
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hev := hpoly_roundtrip p
    change MvPolynomial.aeval (fun _ : Fin P.n => (Polynomial.X : ℚ[X])) Q = p at hev
    rw [hQ0, map_zero] at hev
    exact hp_ne hev.symm
  have hQ_zero : MvPolynomial.aeval (fun i : Fin P.n => f i.succ / f 0) Q = 0 := by
    change MvPolynomial.aeval (fun i : Fin P.n => f i.succ / f 0)
      (Polynomial.aeval (MvPolynomial.X i₀) p) = 0
    rw [hpoly_eval_comp p, hp_eval]
  exact hQ_ne (hInd (hQ_zero.trans
    (map_zero (MvPolynomial.aeval (fun i : Fin P.n => f i.succ / f 0))).symm))

/-- **All-Weight Curve Deduction (`ProjectiveHeights.LevelWith G → LangVojtaCurveWith G`)**:
on curves (`P.n = 1`), `AlpogeProjectiveLevelWith G` implies `AlpogeLangVojtaWith G` across
**all** weights `m : ℕ` (`m = 0` included). -/
theorem levelWith_imp_langVojtaWith_dim_one {G : ℕ → ℕ}
    (hLevel : AlpogeProjectiveLevelWith G) :
    AlpogeLangVojtaCurveWith G := by
  intro g P T m f hForms ⟨hn1, hDiv⟩ hInd F _ _ y hSpec
  cases m with
  | zero =>
      exfalso
      exact not_isDivisorialForm_zero_weight_indep_dim_one hn1 f hDiv hInd
  | succ m' =>
      exact levelWith_imp_langVojtaWith_posWeight hLevel g P T (m' + 1) f hForms
        ⟨Nat.succ_pos m', hDiv⟩ hInd F y hSpec

/-! ## 4. Unit-boundary collapse, `LogGeneral → IsGeneralType`, and `ℙ¹_ℚ` degenerate-boundary barrier -/

/-- At unit boundary `B = ![1]` and degree `e = 0`, `alpogeCount (![1]) (fun _ => 0) y = 0`. -/
theorem alpogeCount_const_one_eq_zero {M : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) :
    alpogeCount (![(1 : MvPolynomial (Fin (M + 1)) ℤ)]) (fun _ => 0) y = 0 := by
  unfold alpogeCount
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  exact @finsum_of_isEmpty _ _ _ ⟨fun hcond => by
    obtain ⟨b, hb⟩ := hcond 0
    rw [Matrix.cons_val_zero, map_one, map_one, pow_zero] at hb
    exact lt_irrefl _ hb⟩ _

/-- At unit boundary `B = ![1]` and degree `e = 0`,
`alpogeBrodyBoundary θ (![1]) (fun _ => 0) y = 0`. -/
theorem alpogeBrodyBoundary_const_one_eq_zero {M : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : F) (y : Fin (M + 1) → F) :
    alpogeBrodyBoundary θ (![(1 : MvPolynomial (Option (Fin (M + 1))) ℤ)]) (fun _ => 0) y = 0 := by
  unfold alpogeBrodyBoundary
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  exact @finsum_of_isEmpty _ _ _ ⟨fun hcond => by
    obtain ⟨b, hb⟩ := hcond 0
    unfold alpogeBrodyValue at hb
    rw [Matrix.cons_val_zero, map_one, map_one, pow_zero] at hb
    exact lt_irrefl _ hb⟩ _

/-- At unit boundary `B = ![1]` and degree `0`, `AlpogeLogGeneral X (![1]) 0` unconditionally
implies `AlpogeIsGeneralType ℚ X.K X.n`. -/
theorem logGeneral_const_one_imp_isGeneralType {M : ℕ} (X : AlpogeSite M)
    (hlog : AlpogeLogGeneral X (![(1 : MvPolynomial (Fin (M + 1)) ℤ)]) 0) :
    AlpogeIsGeneralType ℚ X.K X.n := by
  rcases hlog with ⟨hTr, m, ω, hInd, hOn⟩
  refine ⟨hTr, m, ω, hInd, ?_⟩
  intro i O hDiv
  obtain ⟨t, c, z, hc_mem, hz_unit, hω_eq⟩ := hOn i O hDiv.1
  have hOff : AlpogeOffBoundary
      (fun j : Fin 1 => MvPolynomial.map (algebraMap ℤ ℚ) (![(1 : MvPolynomial (Fin (M + 1)) ℤ)] j))
      0 X.x O := by
    intro b _ _
    refine ⟨0, ?_⟩
    simp
  refine ⟨t, fun a => c a / ∏ e, ∏ l, z a e l, z, ?_, ?_, hω_eq⟩
  · intro a
    change c a / (∏ e, ∏ l, z a e l) ∈ O
    rw [← O.valuation_le_one_iff _, map_div₀, map_prod]
    simp_rw [map_prod]
    have hprod1 : (∏ e : Fin m, ∏ l : Fin X.n, O.valuation (z a e l)) = 1 :=
      Finset.prod_eq_one fun e _ => Finset.prod_eq_one fun l _ => (hz_unit a e l).2 hOff
    rw [hprod1, div_one]
    exact (O.valuation_le_one_iff _).mpr (hc_mem a)
  · intro a e l
    change z a e l ∈ O
    rw [← O.valuation_le_one_iff _, (hz_unit a e l).2 hOff]

/-- Whenever `∀ j, aeval x (g j) = 0` and `x 0 = 1`, `AlpogeOffBoundary g d x O` collapses to
`False` for **every** valuation subring `O` of `K`. -/
theorem not_alpogeOffBoundary_of_forall_aeval_eq_zero {k K : Type} [Field k] [Field K] [Algebra k K]
    {M s : ℕ} (g : Fin s → MvPolynomial (Fin (M + 1)) k) (d : ℕ)
    (x : Fin (M + 1) → K) (hx0 : x 0 = 1)
    (hvan : ∀ j : Fin s, MvPolynomial.aeval x (g j) = 0)
    (O : ValuationSubring K) :
    ¬ AlpogeOffBoundary g d x O := by
  intro hOff
  obtain ⟨b₀, _, hb₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun b : Fin (M + 1) => O.valuation (x b))
      Finset.univ_nonempty
  have hxb₀_ne : x b₀ ≠ 0 := by
    intro h0
    have hv0 : O.valuation (x b₀) = 0 := by rw [h0, map_zero]
    have hv1 : (1 : _) ≤ O.valuation (x b₀) := by
      have := hb₀_max 0 (Finset.mem_univ 0)
      simpa [hx0] using this
    rw [hv0] at hv1
    exact not_le_of_gt zero_lt_one hv1
  have hChart : ∀ i : Fin (M + 1), x i / x b₀ ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff _, map_div₀]
    exact div_le_one_of_le₀ (hb₀_max i (Finset.mem_univ i)) zero_le
  obtain ⟨l, hl⟩ := hOff b₀ hxb₀_ne hChart
  rw [hvan l, zero_div, map_zero] at hl
  exact not_le_of_gt zero_lt_one hl

private noncomputable def ratFuncDerivOp (q : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ)
      (Polynomial.derivative q.num * q.denom - q.num * Polynomial.derivative q.denom) /
    (algebraMap ℚ[X] (RatFunc ℚ) q.denom) ^ 2

private theorem ratFuncDerivOp_div (a b : ℚ[X]) (hb : b ≠ 0) :
    ratFuncDerivOp (algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative a * b - a * Polynomial.derivative b) /
        (algebraMap ℚ[X] (RatFunc ℚ) b) ^ 2 := by
  let q := algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b
  have hbK : algebraMap ℚ[X] (RatFunc ℚ) b ≠ 0 :=
    fun h => hb (RatFunc.algebraMap_injective ℚ (by simpa using h))
  have hqdK : algebraMap ℚ[X] (RatFunc ℚ) q.denom ≠ 0 :=
    fun h => q.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa using h))
  have hcross_K : algebraMap ℚ[X] (RatFunc ℚ) (a * q.denom) =
      algebraMap ℚ[X] (RatFunc ℚ) (q.num * b) := by
    push_cast
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) q.num / algebraMap ℚ[X] (RatFunc ℚ) q.denom = q :=
      RatFunc.num_div_denom q
    dsimp [q] at h1
    exact (div_eq_div_iff hbK hqdK).mp h1.symm
  have hcross : a * q.denom = q.num * b := RatFunc.algebraMap_injective ℚ hcross_K
  have hder := congrArg Polynomial.derivative hcross
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hder
  have hpoly_eq :
      (Polynomial.derivative q.num * q.denom - q.num * Polynomial.derivative q.denom) * b ^ 2 =
        (Polynomial.derivative a * b - a * Polynomial.derivative b) * q.denom ^ 2 := by
    calc (Polynomial.derivative q.num * q.denom - q.num * Polynomial.derivative q.denom) * b ^ 2
        = (Polynomial.derivative q.num * b + q.num * Polynomial.derivative b) * (q.denom * b) -
            (q.num * b) * (Polynomial.derivative q.denom * b + q.denom * Polynomial.derivative b) := by
              ring
      _ = (Polynomial.derivative a * q.denom + a * Polynomial.derivative q.denom) * (q.denom * b) -
            (a * q.denom) * (Polynomial.derivative q.denom * b + q.denom * Polynomial.derivative b) := by
              rw [← hder, ← hcross]
      _ = (Polynomial.derivative a * b - a * Polynomial.derivative b) * q.denom ^ 2 := by ring
  unfold ratFuncDerivOp
  change algebraMap ℚ[X] (RatFunc ℚ)
      (Polynomial.derivative q.num * q.denom - q.num * Polynomial.derivative q.denom) /
      (algebraMap ℚ[X] (RatFunc ℚ) q.denom) ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hqdK) (pow_ne_zero 2 hbK)]
  exact_mod_cast congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly_eq

private noncomputable def ratFuncDerivation : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) where
  toFun := ratFuncDerivOp
  map_add' := fun q₁ q₂ => by
    rw [← RatFunc.num_div_denom q₁, ← RatFunc.num_div_denom q₂]
    have hb₁ : algebraMap ℚ[X] (RatFunc ℚ) q₁.denom ≠ 0 :=
      fun h => q₁.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hb₂ : algebraMap ℚ[X] (RatFunc ℚ) q₂.denom ≠ 0 :=
      fun h => q₂.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa using h))
    rw [div_add_div _ _ hb₁ hb₂, ← map_mul, ← map_mul, ← map_add, ← map_mul,
        ratFuncDerivOp_div _ _ (mul_ne_zero q₁.denom_ne_zero q₂.denom_ne_zero),
        ratFuncDerivOp_div _ _ q₁.denom_ne_zero,
        ratFuncDerivOp_div _ _ q₂.denom_ne_zero]
    simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
    field_simp [hb₁, hb₂]
    ring
  map_smul' := fun c q => by
    change ratFuncDerivOp (algebraMap ℚ (RatFunc ℚ) c * q) =
      algebraMap ℚ (RatFunc ℚ) c * ratFuncDerivOp q
    have hq : q = algebraMap ℚ[X] (RatFunc ℚ) q.num / algebraMap ℚ[X] (RatFunc ℚ) q.denom :=
      (RatFunc.num_div_denom q).symm
    have hc_eq : algebraMap ℚ (RatFunc ℚ) c =
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
      rw [map_one, div_one, ← Polynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) c
    have hlhs : ratFuncDerivOp (algebraMap ℚ (RatFunc ℚ) c * q) =
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.derivative (Polynomial.C c * q.num) * (1 * q.denom) -
            (Polynomial.C c * q.num) * Polynomial.derivative (1 * q.denom)) /
          (algebraMap ℚ[X] (RatFunc ℚ) (1 * q.denom)) ^ 2 := by
      conv_lhs => rw [hc_eq, hq]
      rw [div_mul_div_comm, ← map_mul, ← map_mul,
          ratFuncDerivOp_div _ _ (mul_ne_zero one_ne_zero q.denom_ne_zero)]
    have hrhs : ratFuncDerivOp q =
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.derivative q.num * q.denom - q.num * Polynomial.derivative q.denom) /
          (algebraMap ℚ[X] (RatFunc ℚ) q.denom) ^ 2 := by
      conv_lhs => rw [hq]
      exact ratFuncDerivOp_div _ _ q.denom_ne_zero
    rw [hlhs, hrhs, hc_eq]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      one_mul, map_one, div_one, map_sub, map_mul]
    rw [← mul_div_assoc]
    congr 1
    ring
  map_one_eq_zero' := by
    change ratFuncDerivOp 1 = 0
    have h1 : (1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
      simp
    rw [h1, ratFuncDerivOp_div 1 1 one_ne_zero]
    simp
  leibniz' := fun q₁ q₂ => by
    change ratFuncDerivOp (q₁ * q₂) =
      q₁ * ratFuncDerivOp q₂ + q₂ * ratFuncDerivOp q₁
    have hq₁ : q₁ = algebraMap ℚ[X] (RatFunc ℚ) q₁.num / algebraMap ℚ[X] (RatFunc ℚ) q₁.denom :=
      (RatFunc.num_div_denom q₁).symm
    have hq₂ : q₂ = algebraMap ℚ[X] (RatFunc ℚ) q₂.num / algebraMap ℚ[X] (RatFunc ℚ) q₂.denom :=
      (RatFunc.num_div_denom q₂).symm
    have hb₁ : algebraMap ℚ[X] (RatFunc ℚ) q₁.denom ≠ 0 :=
      fun h => q₁.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hb₂ : algebraMap ℚ[X] (RatFunc ℚ) q₂.denom ≠ 0 :=
      fun h => q₂.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hlhs : ratFuncDerivOp (q₁ * q₂) =
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.derivative (q₁.num * q₂.num) * (q₁.denom * q₂.denom) -
            (q₁.num * q₂.num) * Polynomial.derivative (q₁.denom * q₂.denom)) /
          (algebraMap ℚ[X] (RatFunc ℚ) (q₁.denom * q₂.denom)) ^ 2 := by
      conv_lhs => rw [hq₁, hq₂]
      rw [div_mul_div_comm, ← map_mul, ← map_mul,
          ratFuncDerivOp_div _ _ (mul_ne_zero q₁.denom_ne_zero q₂.denom_ne_zero)]
    have hr₁ : ratFuncDerivOp q₁ =
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.derivative q₁.num * q₁.denom - q₁.num * Polynomial.derivative q₁.denom) /
          (algebraMap ℚ[X] (RatFunc ℚ) q₁.denom) ^ 2 := by
      conv_lhs => rw [hq₁]
      exact ratFuncDerivOp_div _ _ q₁.denom_ne_zero
    have hr₂ : ratFuncDerivOp q₂ =
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.derivative q₂.num * q₂.denom - q₂.num * Polynomial.derivative q₂.denom) /
          (algebraMap ℚ[X] (RatFunc ℚ) q₂.denom) ^ 2 := by
      conv_lhs => rw [hq₂]
      exact ratFuncDerivOp_div _ _ q₂.denom_ne_zero
    have hrhs_eq :
        q₁ * ratFuncDerivOp q₂ + q₂ * ratFuncDerivOp q₁ =
          (algebraMap ℚ[X] (RatFunc ℚ) q₁.num / algebraMap ℚ[X] (RatFunc ℚ) q₁.denom) *
              (algebraMap ℚ[X] (RatFunc ℚ)
                (Polynomial.derivative q₂.num * q₂.denom - q₂.num * Polynomial.derivative q₂.denom) /
                (algebraMap ℚ[X] (RatFunc ℚ) q₂.denom) ^ 2) +
            (algebraMap ℚ[X] (RatFunc ℚ) q₂.num / algebraMap ℚ[X] (RatFunc ℚ) q₂.denom) *
              (algebraMap ℚ[X] (RatFunc ℚ)
                (Polynomial.derivative q₁.num * q₁.denom - q₁.num * Polynomial.derivative q₁.denom) /
                (algebraMap ℚ[X] (RatFunc ℚ) q₁.denom) ^ 2) := by
      rw [hr₁, hr₂]
      exact congrArg₂ (· + ·) (congrArg (· * _) hq₁) (congrArg (· * _) hq₂)
    rw [hlhs, hrhs_eq, div_mul_div_comm, div_mul_div_comm,
        div_add_div _ _ (mul_ne_zero hb₁ (pow_ne_zero 2 hb₂)) (mul_ne_zero hb₂ (pow_ne_zero 2 hb₁)),
        div_eq_div_iff (by rw [map_mul]; exact pow_ne_zero 2 (mul_ne_zero hb₁ hb₂))
          (mul_ne_zero (mul_ne_zero hb₁ (pow_ne_zero 2 hb₂)) (mul_ne_zero hb₂ (pow_ne_zero 2 hb₁)))]
    simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
    ring

private theorem ratFuncDerivation_X : ratFuncDerivation RatFunc.X = 1 := by
  change ratFuncDerivOp RatFunc.X = 1
  have hX : (RatFunc.X : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [← RatFunc.algebraMap_X, map_one, div_one]
  rw [hX, ratFuncDerivOp_div Polynomial.X 1 one_ne_zero]
  simp

/-- **Sharp `ℙ¹_ℚ` (`RatFunc ℚ`) Degenerate-Boundary Collapse of `AlpogeIsLogGeneralType`**:
whenever the boundary polynomials vanish on `x = ![1, RatFunc.X]`
(`∀ j, aeval ![1, RatFunc.X] (B j) = 0`, i.e., omitting the properness guard
`∃ j, aeval X.x (B j) ≠ 0` in `AlpogeLogGeneralWith` / `AlpogeProjectiveLevelWith`), the projective
line `ℙ¹_ℚ` (`K = RatFunc ℚ`, `n = 1`) satisfies `AlpogeIsLogGeneralType B d ![1, RatFunc.X] 1` for
**every** degree `d : ℕ` (witnessed by `ω₀ = dX / X` and `ω₁ = d(X - 1) / (X - 1)`). -/
theorem ratFunc_isLogGeneralType_of_vanishing_boundary {s : ℕ}
    (B : Fin s → MvPolynomial (Fin 2) ℚ) (d : ℕ)
    (hvan : ∀ j : Fin s, MvPolynomial.aeval (![(1 : RatFunc ℚ), RatFunc.X]) (B j) = 0) :
    AlpogeIsLogGeneralType B d (![(1 : RatFunc ℚ), RatFunc.X]) 1 := by
  let K := RatFunc ℚ
  have hX_ne : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  have hX1_ne : (RatFunc.X - 1 : K) ≠ 0 := by
    intro h0
    have hX_eq1 : (RatFunc.X : K) = 1 := sub_eq_zero.mp h0
    have hder := congrArg ratFuncDerivation hX_eq1
    rw [ratFuncDerivation_X, ratFuncDerivation.map_one_eq_zero] at hder
    exact one_ne_zero hder
  let φ_poly : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℚ[X] :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℚ[X]))
  let ψ_mv : ℚ[X] →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  have hψφ : ∀ r : MvPolynomial (Fin 1) ℚ, ψ_mv (φ_poly r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [φ_poly, ψ_mv]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha =>
        fin_cases i
        rw [map_mul, map_mul, ha]
        simp [φ_poly, ψ_mv]
  have hφψ : ∀ f : ℚ[X], φ_poly (ψ_mv f) = f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
    | monomial k c =>
        dsimp [φ_poly, ψ_mv]
        rw [Polynomial.aeval_monomial, map_mul, ← MvPolynomial.C_eq_algebraMap,
            MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, Polynomial.algebraMap_eq,
            Polynomial.C_mul_X_pow_eq_monomial]
  have hInd_X : AlgebraicIndependent ℚ (![(RatFunc.X : K)]) := by
    intro p q hpq
    have hdiff : MvPolynomial.aeval (![(RatFunc.X : K)]) (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    have hev_poly : ∀ r : MvPolynomial (Fin 1) ℚ,
        MvPolynomial.aeval (![(RatFunc.X : K)]) r = algebraMap ℚ[X] K (φ_poly r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
          dsimp [φ_poly]
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          exact IsScalarTower.algebraMap_apply ℚ ℚ[X] K c
      | add a b ha hb =>
          rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
          fin_cases i
          rw [map_mul, map_mul, map_mul, ha]
          dsimp [φ_poly]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero,
              RatFunc.algebraMap_X]
    rw [hev_poly (p - q)] at hdiff
    have he0 : φ_poly (p - q) = 0 :=
      RatFunc.algebraMap_injective ℚ (by simpa using hdiff)
    have hpq0 : p - q = 0 := by rw [← hψφ (p - q), he0, map_zero]
    exact sub_eq_zero.mp hpq0
  have hTr : AlpogeHasTrdeg ℚ K 1 := by
    refine ⟨![(RatFunc.X : K)], ?_⟩
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hInd_X, ⟨fun q => ?_⟩⟩
    let A₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (![(RatFunc.X : K)]))
    have hpoly_in_A₀ : ∀ f : ℚ[X], algebraMap ℚ[X] K f ∈ A₀ := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ =>
          rw [map_add]
          exact A₀.add_mem hf₁ hf₂
      | monomial k c =>
          have hmon : Polynomial.monomial k c = Polynomial.C c * Polynomial.X ^ k := by
            rw [Polynomial.C_mul_X_pow_eq_monomial]
          rw [hmon, map_mul, map_pow]
          have hc_mem : algebraMap ℚ[X] K (Polynomial.C c) ∈ A₀ := by
            have hceq : algebraMap ℚ[X] K (Polynomial.C c) = algebraMap ℚ K c := by
              rw [← Polynomial.algebraMap_eq]
              exact (IsScalarTower.algebraMap_apply ℚ ℚ[X] K c).symm
            rw [hceq]
            exact A₀.algebraMap_mem c
          have hX_mem : algebraMap ℚ[X] K Polynomial.X ∈ A₀ :=
            Algebra.subset_adjoin ⟨0, by rw [Matrix.cons_val_zero, RatFunc.algebraMap_X]⟩
          exact A₀.mul_mem hc_mem (A₀.pow_mem hX_mem k)
    let numA : ↥A₀ := ⟨algebraMap ℚ[X] K q.num, hpoly_in_A₀ q.num⟩
    let denA : ↥A₀ := ⟨algebraMap ℚ[X] K q.denom, hpoly_in_A₀ q.denom⟩
    have hdenK_ne : (denA : K) ≠ 0 :=
      fun h => q.denom_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa [denA] using h))
    have hdenA_ne : denA ≠ 0 := fun h => hdenK_ne (congrArg Subtype.val h)
    refine ⟨Polynomial.C denA * Polynomial.X - Polynomial.C numA, ?_, ?_⟩
    · intro h0
      have hc1 : (Polynomial.C denA * Polynomial.X - Polynomial.C numA).coeff 1 = 0 := by
        rw [h0, Polynomial.coeff_zero]
      simp at hc1
      exact hdenA_ne hc1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change (denA : K) * q - (numA : K) = 0
      have hdiv : (numA : K) / (denA : K) = q := RatFunc.num_div_denom q
      calc (denA : K) * q - (numA : K)
          = (denA : K) * ((numA : K) / (denA : K)) - (numA : K) :=
              congrArg (fun w : K => (denA : K) * w - (numA : K)) hdiv.symm
        _ = 0 := by rw [mul_div_cancel₀ _ hdenK_ne, sub_self]
  let baseForm : AlpogePluriForm ℚ K 1 1 :=
    PiTensorProduct.tprod K (fun _ : Fin 1 => alpogeWedgeD ℚ 1 ![(RatFunc.X : K)])
  let ω₀ : AlpogePluriForm ℚ K 1 1 := ((1 : K) / (RatFunc.X : K)) • baseForm
  let ω₁ : AlpogePluriForm ℚ K 1 1 :=
    ((1 : K) / ((RatFunc.X : K) - 1)) •
      PiTensorProduct.tprod K (fun _ : Fin 1 => alpogeWedgeD ℚ 1 ![(RatFunc.X : K) - 1])
  have hω₀_ne : ω₀ ≠ 0 := by
    let L_kaehler : Ω[K⁄ℚ] →ₗ[K] K := ratFuncDerivation.liftKaehlerDifferential
    let alt1 : Ω[K⁄ℚ] [⋀^Fin 1]→ₗ[K] K :=
      { toFun := fun v => L_kaehler (v 0)
        map_update_add' := fun m i x y => by
          fin_cases i
          simp [map_add]
        map_update_smul' := fun m i c x => by
          fin_cases i
          simp [map_smul]
        map_eq_zero_of_eq' := fun v i j _ hij =>
          (hij (Subsingleton.elim i j)).elim }
    let W1 : ⋀[K]^1 Ω[K⁄ℚ] →ₗ[K] K := exteriorPower.alternatingMapLinearEquiv alt1
    let mult1 : MultilinearMap K (fun _ : Fin 1 => ⋀[K]^1 Ω[K⁄ℚ]) K :=
      { toFun := fun w => W1 (w 0)
        map_update_add' := fun m i x y => by
          fin_cases i
          simp [map_add]
        map_update_smul' := fun m i c x => by
          fin_cases i
          simp [map_smul] }
    let T1 : AlpogePluriForm ℚ K 1 1 →ₗ[K] K := PiTensorProduct.lift mult1
    have hT_base : T1 baseForm = 1 := by
      dsimp [T1, baseForm, mult1, W1, alpogeWedgeD, alt1, L_kaehler]
      rw [PiTensorProduct.lift.tprod]
      change exteriorPower.alternatingMapLinearEquiv alt1
          (exteriorPower.ιMulti K 1 fun i => KaehlerDifferential.D ℚ K (![(RatFunc.X : K)] i)) = 1
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change ratFuncDerivation.liftKaehlerDifferential (KaehlerDifferential.D ℚ K RatFunc.X) = 1
      rw [Derivation.liftKaehlerDifferential_comp_D, ratFuncDerivation_X]
    intro h0
    have hT0 : T1 ω₀ = 0 := by rw [h0, map_zero]
    dsimp [ω₀] at hT0
    rw [map_smul, hT_base, smul_eq_mul, mul_one] at hT0
    exact (one_div_ne_zero hX_ne) hT0
  have hwedge_eq : alpogeWedgeD ℚ 1 ![(RatFunc.X : K) - 1] =
      alpogeWedgeD ℚ 1 ![(RatFunc.X : K)] := by
    unfold alpogeWedgeD
    congr 1
    ext i
    fin_cases i
    simp [map_sub]
  have hω₁_ratio : ω₁ = ((RatFunc.X : K) / ((RatFunc.X : K) - 1)) • ω₀ := by
    dsimp [ω₁, ω₀, baseForm]
    rw [hwedge_eq, smul_smul]
    congr 1
    field_simp [hX_ne, hX1_ne]
  have hpoly_eval_single : ∀ (w : K) (f : ℚ[X]),
      MvPolynomial.aeval (![w]) (ψ_mv f) = Polynomial.aeval w f := by
    intro w f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, map_add, hp₁, hp₂]
    | monomial k c =>
        dsimp [ψ_mv]
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            map_mul, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_C,
            map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hInd_ratio : AlgebraicIndependent ℚ (![(RatFunc.X : K) / ((RatFunc.X : K) - 1)]) := by
    intro p q hpq
    have hdiff : MvPolynomial.aeval (![(RatFunc.X : K) / ((RatFunc.X : K) - 1)]) (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    let u : K := (RatFunc.X : K) / ((RatFunc.X : K) - 1)
    let r_poly : ℚ[X] := φ_poly (p - q)
    have hr_eval : Polynomial.aeval u r_poly = 0 := by
      rw [← hpoly_eval_single u r_poly]
      dsimp [r_poly, u]
      rw [hψφ (p - q), hdiff]
    have hr0 : r_poly = 0 := by
      by_contra hr_ne
      have hu_alg : IsAlgebraic ℚ u := ⟨r_poly, hr_ne, hr_eval⟩
      have hsub : u - 1 = ((RatFunc.X : K) - 1)⁻¹ := by
        dsimp [u]
        rw [div_sub_one hX1_ne]
        have hnum : (RatFunc.X : K) - ((RatFunc.X : K) - 1) = 1 := by ring
        rw [hnum, one_div]
      have hX_from_u : (RatFunc.X : K) = u * (u - 1)⁻¹ := by
        rw [hsub, inv_inv]
        dsimp [u]
        exact (div_mul_cancel₀ (RatFunc.X : K) hX1_ne).symm
      have hu_int : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu_alg
      have hu1_int : IsIntegral ℚ (u - 1) := hu_int.sub isIntegral_one
      have hu1_inv_int : IsIntegral ℚ (u - 1)⁻¹ :=
        isAlgebraic_iff_isIntegral.mp
          (isAlgebraic_inv_of_isAlgebraic (isAlgebraic_iff_isIntegral.mpr hu1_int))
      have hX_alg : IsAlgebraic ℚ (RatFunc.X : K) := by
        rw [hX_from_u]
        exact isAlgebraic_iff_isIntegral.mpr (hu_int.mul hu1_inv_int)
      obtain ⟨px, hpx_ne, hpx_eval⟩ := hX_alg
      let Qx : MvPolynomial (Fin 1) ℚ := ψ_mv px
      have hQx_ne : Qx ≠ 0 := by
        intro h0
        have hid := hφψ px
        change φ_poly Qx = px at hid
        rw [h0, map_zero] at hid
        exact hpx_ne hid.symm
      have hQx_eval : MvPolynomial.aeval (![(RatFunc.X : K)]) Qx = 0 := by
        dsimp [Qx]
        rw [hpoly_eval_single (RatFunc.X : K) px, hpx_eval]
      exact hQx_ne (hInd_X (by simpa using hQx_eval))
    have hpq0 : p - q = 0 := by
      dsimp [r_poly] at hr0
      rw [← hψφ (p - q), hr0, map_zero]
    exact sub_eq_zero.mp hpq0
  have hvec : ∀ w : K, (![w] : Fin 1 → K) = (fun _ => w) :=
    fun w => funext fun j => by fin_cases j; rfl
  refine ⟨hTr, 1, ![ω₀, ω₁], ⟨hω₀_ne, ![(RatFunc.X : K) / ((RatFunc.X : K) - 1)], hInd_ratio, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exact hω₁_ratio
  · intro i O _
    have hnotOff : ¬ AlpogeOffBoundary B d (![(1 : K), RatFunc.X]) O :=
      not_alpogeOffBoundary_of_forall_aeval_eq_zero B d (![(1 : K), RatFunc.X]) rfl hvan O
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ _ => (RatFunc.X : K), fun _ => O.one_mem,
        fun _ _ _ => ⟨hX_ne, fun h => (hnotOff h).elim⟩, ?_⟩
      simp [ω₀, baseForm, ← hvec]
      rfl
    · refine ⟨1, fun _ => 1, fun _ _ _ => (RatFunc.X : K) - 1, fun _ => O.one_mem,
        fun _ _ _ => ⟨hX1_ne, fun h => (hnotOff h).elim⟩, ?_⟩
      simp [ω₁, ← hvec]
      rfl

end TruthMines.BombieriLangHeightsAndSearchAlgorithms
