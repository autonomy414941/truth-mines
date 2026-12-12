/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Computability.Partrec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# `SzpiroConjecture` 3-to-2 Collapse, Cross-File `SzpiroConjectureSharp → SzpiroConjecture` Deduction, Global Integral Minimality, and `ε = 1 / 5` `sizeRoot` Degeneracy

This module formalizes the untouched `SzpiroConjecture.lean` (lines 1–195) together with its
cross-file relationship to `SzpiroConjectureSharp.lean` (lines 1–255) from Levent Alpöge's
December 7, 2026 41-statement archive:

1. **Unconditional Settlement of `SzpiroConjecture.ConstantComputable` & Exact 3-to-2 Collapse of
   `SzpiroConjecture.Statement` (`primrec₂_alpogeTower`, `alpogeSzpiroConstantComputable_holds`,
   `alpogeSzpiroStatement_iff_two_clauses`)**:
   Proves by primitive recursion that `alpogeSzpiroFieldSharpConst alpogeSharpConstant` is
   `Primrec₂` (and hence `Computable₂`), settling `SzpiroConjecture.ConstantComputable`
   unconditionally and collapsing `SzpiroConjecture.Statement` without weakening to
   `AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals`.
2. **Exact Cross-File Deduction `SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`
   (`szpiroSharpExplicitConst_le_szpiroTowerConst`, `alpogeSzpiroSharpOverField_imp_szpiroOverField`,
   `alpogeSzpiroSharpOverRationals_imp_szpiroOverRationals`,
   `alpogeSzpiroSharpStatement_imp_szpiroStatement`)**:
   Proves symbolically for all `(d, m : ℕ)` (with zero `native_decide` or numerical approximation)
   that `7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
   7 * alpogeTower (100 * (d + 1)) (d + (36 * m + 40)) + 72`, deducing `SzpiroConjecture.Statement`
   unconditionally from `SzpiroConjectureSharp.Statement`.
3. **Unconditional Existence of Globally Minimal Integral Weierstrass Models over `ℤ` &
   `1728` Discriminant Dominance (`exists_isGloballyMinimal_over_int`,
   `discriminant_term_le_two_mul_max_c4_c6`, `one_thousand_seven_twenty_eight_le_max_invariants`)**:
   Proves that every elliptic curve `E : WeierstrassCurve ℚ` with `E.Δ ≠ 0` is `ℚ`-isomorphic to an
   integral model `W : WeierstrassCurve ℤ` satisfying `W.Δ ≠ 0` and `AlpogeIsGloballyMinimal W`,
   and proves `1728 * |W.Δ| ≤ 2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2)`.
4. **All-Prime Kodaira Type `I₀` / `I_{n+1}` Exact Tate–Ogg Conductor Exponents (`0` and `1`) &
   Sharp `ε = 1 / 5` `sizeRoot` Degeneracy Barrier (`isTateForm_typeI_zero_conductorExponent_eq_zero`,
   `isTateForm_typeI_succ_ogg_eq_one`, `alpogeSizeRoot_degenerate_at_one_fifth`,
   `alpogeSizeRoot_denom_pos_shifted`)**:
   Proves for every prime `p` and `W : WeierstrassCurve ℤ_[p]` that `IsTateForm W (.typeI 0)` forces
   `W.Δ.valuation = 0` and `conductorExponent E = 0`, `IsTateForm W (.typeI (n + 1))` forces
   `W.Δ.valuation = n + 1` and Ogg value `f = 1` (`conductorExponent E ≤ 1`), while at the
   unshifted threshold `ε = 1 / 5`, `alpogeSizeRoot (1 / 5) K N = 6` collapses independently of
   `K` and the conductor `N`, explaining the `n + 5` (`ε ≤ 1 / 6 < 1 / 5`) shift in `OverRationals`.
-/

set_option autoImplicit false

namespace TruthMines.SzpiroAndSharpMordellCollapses

open scoped BigOperators Classical
open IsDedekindDomain MeasureTheory Module NumberField WeierstrassCurve

/-! ## 1. Verbatim `SzpiroConjecture` & `SzpiroConjectureSharp` definitions -/

/-- Verbatim `AbcStatement.tower` (`SzpiroConjecture.lean` line 10). -/
def alpogeTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ alpogeTower h x

/-- Verbatim `ExplicitConstantsForm.integerConstant` (`SzpiroConjecture.lean` line 20). -/
def alpogeIntegerConstant (n : ℕ) : ℕ := alpogeTower 3 (12 * n + 90)

/-- Verbatim `ExplicitConstantsForm.sharpConstant` (`SzpiroConjecture.lean` line 22). -/
def alpogeSharpConstant (d n : ℕ) : ℕ := alpogeTower (100 * (d + 1)) (d + n)

/-- Verbatim `Corollaries.szpiroIndex` (`SzpiroConjecture.lean` line 77). -/
def alpogeSzpiroIndex (m : ℕ) : ℕ := 36 * m + 40

/-- Verbatim `Corollaries.szpiroFieldSharpConst` (`SzpiroConjecture.lean` line 85). -/
def alpogeSzpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ :=
  7 * C d (alpogeSzpiroIndex m) + 72

/-- Explicit height-2 factorial schedule from `SzpiroConjectureSharp.OverField` (line 240). -/
def alpogeSzpiroSharpExplicitConst (d m : ℕ) : ℕ :=
  7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72

/-- Verbatim `Corollaries.IsGloballyMinimal` (`SzpiroConjecture.lean` line 30). -/
def AlpogeIsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

/-- Verbatim `Corollaries.DivAt` (`SzpiroConjecture.lean` line 38). -/
def AlpogeDivAt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

/-- Verbatim `Corollaries.IntegralAt` (`SzpiroConjecture.lean` line 41). -/
def AlpogeIntegralAt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  AlpogeDivAt v W.a₁ 0 ∧ AlpogeDivAt v W.a₂ 0 ∧ AlpogeDivAt v W.a₃ 0 ∧
    AlpogeDivAt v W.a₄ 0 ∧ AlpogeDivAt v W.a₆ 0

/-- Verbatim `Corollaries.IsModelAt` (`SzpiroConjecture.lean` line 44). -/
def AlpogeIsModelAt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ AlpogeIntegralAt v W'

/-- Verbatim `Corollaries.minDiscOrd` (`SzpiroConjecture.lean` line 47). -/
noncomputable def alpogeMinDiscOrd {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', AlpogeIsModelAt v W W' ∧ ¬ AlpogeDivAt v W'.Δ (n + 1)}

/-- Verbatim `Corollaries.condExp` (`SzpiroConjecture.lean` line 51). -/
noncomputable def alpogeCondExp {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if alpogeMinDiscOrd v W = 0 then 0
  else if ∃ W', AlpogeIsModelAt v W W' ∧
      ¬ AlpogeDivAt v W'.Δ (alpogeMinDiscOrd v W + 1) ∧ ¬ AlpogeDivAt v W'.c₄ 1 then 1
  else 2

/-- Verbatim `Corollaries.logMinDisc` (`SzpiroConjecture.lean` line 56). -/
noncomputable def alpogeLogMinDisc {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F),
    (alpogeMinDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    (Module.finrank ℚ F : ℝ)

/-- Verbatim `Corollaries.logTameCond` (`SzpiroConjecture.lean` line 60). -/
noncomputable def alpogeLogTameCond {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F),
    (alpogeCondExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    (Module.finrank ℚ F : ℝ)

/-- Verbatim `AbcStatement.absoluteLogHeight` (`SzpiroConjectureSharp.lean` line 22). -/
noncomputable def alpogeAbsoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ F : ℝ)

/-- Verbatim `Corollaries.jInv` (`SzpiroConjectureSharp.lean` line 73). -/
def alpogeJInv {F : Type} [Field F] (W : WeierstrassCurve F) : F :=
  W.c₄ ^ 3 / W.Δ

/-- Verbatim `Corollaries.naiveCurveHeight` (`SzpiroConjectureSharp.lean` line 98). -/
noncomputable def alpogeNaiveCurveHeight {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  alpogeLogMinDisc W +
    (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (alpogeJInv W)‖)) / (Module.finrank ℚ F : ℝ)

/-- Verbatim `Corollaries.twoCubic` (`SzpiroConjectureSharp.lean` line 87). -/
def alpogeTwoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Verbatim `Corollaries.curveArea` (`SzpiroConjectureSharp.lean` line 90). -/
noncomputable def alpogeCurveArea (W : WeierstrassCurve ℂ) : ℝ :=
  2 * ∫ x : ℂ, ‖alpogeTwoCubic W x‖⁻¹

/-- Verbatim `Corollaries.faltingsHeightInt` (`SzpiroConjectureSharp.lean` line 92). -/
noncomputable def alpogeFaltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * Real.log (alpogeCurveArea (W.map (Int.castRingHom ℂ)))

/-- Verbatim `Corollaries.SzpiroFieldSharpWith` (`SzpiroConjecture.lean` line 79). -/
def AlpogeSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      alpogeLogMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (alpogeLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / d) + C d m

/-- Verbatim `Corollaries.JInvariantHeightFieldSharpWith` (`SzpiroConjectureSharp.lean` line 119). -/
def AlpogeJInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      alpogeAbsoluteLogHeight (alpogeJInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (alpogeLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / d) + C d m

/-- Verbatim `Corollaries.GeneralisedSzpiroFieldSharpWith` (`SzpiroConjectureSharp.lean` line 125). -/
def AlpogeGeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      alpogeNaiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (alpogeLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / d) + C d m

/-- Verbatim `ConductorCount.KodairaSymbol` (`SzpiroConjecture.lean` line 91). -/
inductive AlpogeKodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

/-- Verbatim `KodairaSymbol.componentCount` (`SzpiroConjecture.lean` line 101). -/
def AlpogeKodairaSymbol.componentCount : AlpogeKodairaSymbol → ℕ
  | .typeI n => max n 1
  | .typeII => 1
  | .typeIII => 2
  | .typeIV => 3
  | .typeIStar n => n + 5
  | .typeIVStar => 7
  | .typeIIIStar => 8
  | .typeIIStar => 9

/-- Verbatim `ConductorCount.HasCoefficientOrders` (`SzpiroConjecture.lean` line 113). -/
def AlpogeHasCoefficientOrders {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

/-- Verbatim `ConductorCount.HasCuspAtOrigin` (`SzpiroConjecture.lean` line 117). -/
def AlpogeHasCuspAtOrigin {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

/-- Verbatim `ConductorCount.cubicDisc` (`SzpiroConjecture.lean` line 120). -/
noncomputable def alpogeCubicDisc {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

/-- Verbatim `ConductorCount.HasStarOrders` (`SzpiroConjecture.lean` line 124). -/
def AlpogeHasStarOrders {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  AlpogeHasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

/-- Verbatim `ConductorCount.SatisfiesStarCondition` (`SzpiroConjecture.lean` line 127). -/
def AlpogeSatisfiesStarCondition {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

/-- Verbatim `ConductorCount.IsTateForm` (`SzpiroConjecture.lean` line 131). -/
def AlpogeIsTateForm {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    AlpogeKodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => AlpogeHasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => AlpogeHasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => AlpogeHasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => AlpogeHasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ alpogeCubicDisc W
  | .typeIStar (n + 1) => AlpogeHasStarOrders W (n + 1) ∧ AlpogeSatisfiesStarCondition W (n + 1)
  | .typeIVStar => AlpogeHasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => AlpogeHasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => AlpogeHasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

/-- Verbatim `ConductorCount.IsModelOf` (`SzpiroConjecture.lean` line 144). -/
def AlpogeIsModelOf {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

/-- Verbatim `ConductorCount.oggValues` (`SzpiroConjecture.lean` line 147). -/
def alpogeOggValues {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : AlpogeKodairaSymbol),
    AlpogeIsModelOf W E ∧ AlpogeIsTateForm W κ ∧
      f + κ.componentCount = W.Δ.valuation + 1}

/-- Verbatim `ConductorCount.conductorExponent` (`SzpiroConjecture.lean` line 151). -/
noncomputable def alpogeConductorExponent {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) : ℕ :=
  sInf (alpogeOggValues E)

/-- Verbatim `ConductorCount.conductor` (`SzpiroConjecture.lean` line 153). -/
noncomputable def alpogeConductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ alpogeConductorExponent (E.baseChange ℚ_[p])

/-- Verbatim `Corollaries.sizeRoot` (`SzpiroConjecture.lean` line 166). -/
noncomputable def alpogeSizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

/-- Verbatim `Corollaries.nonsingularPoints` (`SzpiroConjectureSharp.lean` line 222). -/
def alpogeNonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

/-- Verbatim `Corollaries.localIndex` (`SzpiroConjectureSharp.lean` line 228). -/
noncomputable def alpogeLocalIndex {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (alpogeNonsingularPoints W)).index

/-- Verbatim `Corollaries.tamagawaProduct` (`SzpiroConjectureSharp.lean` line 231). -/
noncomputable def alpogeTamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    alpogeLocalIndex (W.baseChange ℤ_[p])

/-- Verbatim `SzpiroConjecture.OverField` (`SzpiroConjecture.lean` line 171). -/
def AlpogeSzpiroOverField : Prop :=
  AlpogeSzpiroFieldSharpWith (alpogeSzpiroFieldSharpConst alpogeSharpConstant)

/-- Verbatim `SzpiroConjecture.ConstantComputable` (`SzpiroConjecture.lean` line 174). -/
def AlpogeSzpiroConstantComputable : Prop :=
  Computable₂ (alpogeSzpiroFieldSharpConst alpogeSharpConstant)

/-- Verbatim `SzpiroConjecture.OverRationals` (`SzpiroConjecture.lean` line 178). -/
def AlpogeSzpiroOverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → AlpogeIsGloballyMinimal W →
    ∀ (B : ℝ), B = alpogeSizeRoot (1 / ((n + 5 : ℕ) + 1))
      (alpogeIntegerConstant (n + 5)) (alpogeConductor (W.baseChange ℚ)) →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12

/-- Verbatim `SzpiroConjecture.Statement` (`SzpiroConjecture.lean` line 185). -/
def AlpogeSzpiroStatement : Prop :=
  AlpogeSzpiroOverField ∧ AlpogeSzpiroConstantComputable ∧ AlpogeSzpiroOverRationals

/-- Verbatim `SzpiroConjectureSharp.OverField` (`SzpiroConjectureSharp.lean` line 239). -/
def AlpogeSzpiroSharpOverField : Prop :=
  ∀ C, C = alpogeSzpiroSharpExplicitConst →
    AlpogeSzpiroFieldSharpWith C ∧ AlpogeJInvariantHeightFieldSharpWith C ∧
      AlpogeGeneralisedSzpiroFieldSharpWith C

/-- Verbatim `SzpiroConjectureSharp.OverRationals` (`SzpiroConjectureSharp.lean` line 244). -/
def AlpogeSzpiroSharpOverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → AlpogeIsGloballyMinimal W →
    ∀ (B : ℝ), B = alpogeSizeRoot (1 / ((n + 5 : ℕ) + 1))
      (alpogeIntegerConstant (n + 5)) (alpogeConductor (W.baseChange ℚ)) →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧
      alpogeFaltingsHeightInt W ≤ Real.log B ∧
      ∀ k : ℕ, 1 ≤ k → (alpogeTamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Statement` (`SzpiroConjectureSharp.lean` line 251). -/
def AlpogeSzpiroSharpStatement : Prop :=
  AlpogeSzpiroSharpOverField ∧ AlpogeSzpiroSharpOverRationals

/-! ## 2. Unconditional settlement of `ConstantComputable` & 3-to-2 collapse of `SzpiroConjecture.Statement` -/

private theorem primrec_two_pow : Primrec (fun k : ℕ => 2 ^ k) := by
  have h := Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => dsimp at ih ⊢; rw [ih, pow_succ']

/-- `alpogeTower` is primitive recursive in both arguments. -/
theorem primrec₂_alpogeTower : Primrec₂ alpogeTower := by
  have h := Primrec.nat_rec' Primrec.fst Primrec.snd
    (primrec_two_pow.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun ⟨m, x⟩ => by
    induction m with
    | zero => rfl
    | succ k ih => dsimp at ih ⊢; rw [ih]; rfl

/-- `alpogeSharpConstant` is primitive recursive in `(d, n)`. -/
theorem primrec₂_alpogeSharpConstant : Primrec₂ alpogeSharpConstant := by
  have h1 : Primrec (fun p : ℕ × ℕ => 100 * (p.1 + 1)) :=
    Primrec.nat_mul.comp (Primrec.const 100) (Primrec.succ.comp Primrec.fst)
  have h2 : Primrec (fun p : ℕ × ℕ => p.1 + p.2) :=
    Primrec.nat_add.comp Primrec.fst Primrec.snd
  exact primrec₂_alpogeTower.comp h1 h2

/-- `alpogeSzpiroFieldSharpConst alpogeSharpConstant` is primitive recursive in `(d, m)`. -/
theorem primrec₂_alpogeSzpiroFieldSharpConst :
    Primrec₂ (alpogeSzpiroFieldSharpConst alpogeSharpConstant) := by
  have hIdx : Primrec (fun p : ℕ × ℕ => alpogeSzpiroIndex p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 36) Primrec.snd)
      (Primrec.const 40)
  have hC : Primrec (fun p : ℕ × ℕ => alpogeSharpConstant p.1 (alpogeSzpiroIndex p.2)) :=
    primrec₂_alpogeSharpConstant.comp Primrec.fst hIdx
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 7) hC)
    (Primrec.const 72)

/-- **Unconditional Proof of `SzpiroConjecture.ConstantComputable`**. -/
theorem alpogeSzpiroConstantComputable_holds : AlpogeSzpiroConstantComputable :=
  primrec₂_alpogeSzpiroFieldSharpConst.to_comp

/-- **Exact Non-Weakening 3-to-2 Clause Collapse of `SzpiroConjecture.Statement`**. -/
theorem alpogeSzpiroStatement_iff_two_clauses :
    AlpogeSzpiroStatement ↔ AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals :=
  ⟨fun h => ⟨h.1, h.2.2⟩,
   fun h => ⟨h.1, alpogeSzpiroConstantComputable_holds, h.2⟩⟩

/-! ## 3. Symbolic factorial-vs-tower domination & cross-file `SzpiroConjectureSharp → SzpiroConjecture` -/

private theorem id_le_two_pow (k : ℕ) : k ≤ 2 ^ k :=
  Nat.le_of_lt k.lt_two_pow_self

private theorem alpogeTower_mono_left (x : ℕ) : Monotone (fun h => alpogeTower h x) := by
  refine monotone_nat_of_le_succ fun h => ?_
  change alpogeTower h x ≤ 2 ^ alpogeTower h x
  exact id_le_two_pow _

private theorem factorial_le_self_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Nat.factorial_succ]
      calc (n + 1) * n.factorial
          ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
        _ ≤ (n + 1) * (n + 1) ^ n :=
            Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) n)
        _ = (n + 1) ^ (n + 1) := (pow_succ' (n + 1) n).symm

private theorem four_mul_le_two_pow_of_ge_four {k : ℕ} (hk : 4 ≤ k) : 4 * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => decide
  | succ t ih =>
      have h1 : 4 + (t + 1) = (4 + t) + 1 := by omega
      rw [h1, pow_succ]
      have hpos : 4 ≤ 4 * (4 + t) := by omega
      omega

/-- Symbolic domination across **all** `(d, m : ℕ)`: the height-2 factorial constant
`alpogeSzpiroSharpExplicitConst d m` in `SzpiroConjectureSharp.OverField` is bounded above by the
tower constant `alpogeSzpiroFieldSharpConst alpogeSharpConstant d m` in `SzpiroConjecture.OverField`. -/
theorem szpiroSharpExplicitConst_le_szpiroTowerConst (d m : ℕ) :
    alpogeSzpiroSharpExplicitConst d m ≤
      alpogeSzpiroFieldSharpConst alpogeSharpConstant d m := by
  unfold alpogeSzpiroSharpExplicitConst alpogeSzpiroFieldSharpConst alpogeSharpConstant
    alpogeSzpiroIndex
  refine Nat.add_le_add_right (Nat.mul_le_mul_left 7 ?_) 72
  let N : ℕ := d + (36 * m + 40)
  have hN40 : 40 ≤ N := by dsimp [N]; omega
  have hd3_le : d + 3 ≤ N := by dsimp [N]; omega
  have hm42_le : 36 * m + 42 ≤ 2 * N := by dsimp [N]; omega
  have hfac_le : (d + 3).factorial ≤ N ^ N :=
    le_trans (factorial_le_self_pow (d + 3))
      (le_trans (Nat.pow_le_pow_left hd3_le (d + 3))
        (Nat.pow_le_pow_right (by omega : 0 < N) hd3_le))
  have hexp1 : (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ 4 * N ^ (160 * N + 2) := by
    calc (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2
        ≤ (N ^ N) ^ 160 * (2 * N) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hfac_le 160) (Nat.pow_le_pow_left hm42_le 2)
      _ = 4 * N ^ (160 * N + 2) := by
          rw [← pow_mul, mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm 4 (N ^ 2),
            ← mul_assoc, ← pow_add, mul_comm N 160, mul_comm 4]
  have hexp2 : 4 * N ^ (160 * N + 2) ≤ 2 ^ (160 * N ^ 2 + 2 * N + 2) := by
    calc 4 * N ^ (160 * N + 2)
        ≤ 2 ^ 2 * (2 ^ N) ^ (160 * N + 2) :=
          Nat.mul_le_mul (by decide : 4 ≤ 2 ^ 2)
            (Nat.pow_le_pow_left (id_le_two_pow N) (160 * N + 2))
      _ = 2 ^ (160 * N ^ 2 + 2 * N + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hpoly_le_pow : 160 * N ^ 2 + 2 * N + 2 ≤ 2 ^ (2 ^ N) := by
    have h4N : 4 * N ≤ 2 ^ N := four_mul_le_two_pow_of_ge_four (by omega : 4 ≤ N)
    have hcub : 160 * N ^ 2 + 2 * N + 2 ≤ N ^ 4 := by
      have h161 : 161 ≤ N ^ 2 := by nlinarith
      nlinarith
    calc 160 * N ^ 2 + 2 * N + 2
        ≤ N ^ 4 := hcub
      _ ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_left (id_le_two_pow N) 4
      _ = 2 ^ (4 * N) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ N) := Nat.pow_le_pow_right (by decide) h4N
  have hinner_le : (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ alpogeTower (100 * d + 98) N := by
    have h3 : (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ alpogeTower 3 N :=
      le_trans hexp1 (le_trans hexp2 (Nat.pow_le_pow_right (by decide) hpoly_le_pow))
    exact le_trans h3 (alpogeTower_mono_left N (by omega : 3 ≤ 100 * d + 98))
  have hsplit : 100 * (d + 1) = (100 * d + 98) + 1 + 1 := by omega
  have hsucc : ∀ h x : ℕ, alpogeTower (h + 1) x = 2 ^ alpogeTower h x := fun _ _ => rfl
  change 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤ alpogeTower (100 * (d + 1)) N
  rw [hsplit, hsucc, hsucc]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hinner_le)

/-- `AlpogeSzpiroFieldSharpWith` is monotone in the additive constant schedule `C`. -/
theorem alpogeSzpiroFieldSharpWith_mono {C₁ C₂ : ℕ → ℕ → ℕ}
    (hle : ∀ d m, C₁ d m ≤ C₂ d m) (h₁ : AlpogeSzpiroFieldSharpWith C₁) :
    AlpogeSzpiroFieldSharpWith C₂ := by
  intro d m F _ _ hd W hΔ
  have hbound := h₁ d m F hd W hΔ
  have hC : (C₁ d m : ℝ) ≤ (C₂ d m : ℝ) := by exact_mod_cast hle d m
  linarith

/-- Cross-file `OverField` deduction: `SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField`. -/
theorem alpogeSzpiroSharpOverField_imp_szpiroOverField
    (h : AlpogeSzpiroSharpOverField) : AlpogeSzpiroOverField :=
  alpogeSzpiroFieldSharpWith_mono szpiroSharpExplicitConst_le_szpiroTowerConst (h _ rfl).1

/-- Cross-file `OverRationals` deduction:
`SzpiroConjectureSharp.OverRationals → SzpiroConjecture.OverRationals`. -/
theorem alpogeSzpiroSharpOverRationals_imp_szpiroOverRationals
    (h : AlpogeSzpiroSharpOverRationals) : AlpogeSzpiroOverRationals :=
  fun n W hΔ hmin B hB => (h n W hΔ hmin B hB).1

/-- **Full Cross-File Deduction (`SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`)**. -/
theorem alpogeSzpiroSharpStatement_imp_szpiroStatement
    (h : AlpogeSzpiroSharpStatement) : AlpogeSzpiroStatement :=
  ⟨alpogeSzpiroSharpOverField_imp_szpiroOverField h.1,
   alpogeSzpiroConstantComputable_holds,
   alpogeSzpiroSharpOverRationals_imp_szpiroOverRationals h.2⟩

/-! ## 4. Unconditional existence of globally minimal integral Weierstrass models & `1728` identity -/

/-- Exact invariant identity `c₄³ - c₆² = 1728 Δ` on every `WeierstrassCurve R`. -/
theorem weierstrass_c4_cube_sub_c6_sq {R : Type} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  dsimp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- In `AlpogeSzpiroOverRationals`, the discriminant term `1728 * |W.Δ|` is unconditionally bounded
above by `2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2)`. -/
theorem discriminant_term_le_two_mul_max_c4_c6 (W : WeierstrassCurve ℤ) :
    1728 * |W.Δ| ≤ 2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hid := congrArg abs (weierstrass_c4_cube_sub_c6_sq W)
  rw [abs_mul, show |(1728 : ℤ)| = 1728 by decide] at hid
  have htri : |W.c₄ ^ 3 - W.c₆ ^ 2| ≤ |W.c₄ ^ 3| + |W.c₆ ^ 2| := by
    have h0 : |W.c₄ ^ 3 + -W.c₆ ^ 2| ≤ |W.c₄ ^ 3| + |-W.c₆ ^ 2| :=
      abs_add_le (W.c₄ ^ 3) (-W.c₆ ^ 2)
    rw [← sub_eq_add_neg, abs_neg] at h0
    exact h0
  have hc4 : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow W.c₄ 3
  have hc6 : |W.c₆ ^ 2| = W.c₆ ^ 2 := abs_eq_self.mpr (sq_nonneg W.c₆)
  have h1 : |W.c₄| ^ 3 ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := le_max_left _ _
  have h2 : W.c₆ ^ 2 ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := le_max_right _ _
  linarith

/-- Whenever `W.Δ ≠ 0`, `1728 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|)`. -/
theorem one_thousand_seven_twenty_eight_le_max_invariants
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1728 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
  le_trans (by linarith [Int.one_le_abs hΔ] : (1728 : ℤ) ≤ 1728 * |W.Δ|) (le_max_right _ _)

/-- Every elliptic curve `E : WeierstrassCurve ℚ` with `E.Δ ≠ 0` admits a `ℚ`-variable change
`C₀ : VariableChange ℚ` to an integral model `W₀ : WeierstrassCurve ℤ` with `W₀.Δ ≠ 0`. -/
theorem exists_integral_weierstrass_model_over_rat
    (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) :
    ∃ (C₀ : WeierstrassCurve.VariableChange ℚ) (W₀ : WeierstrassCurve ℤ),
      W₀.baseChange ℚ = C₀ • E ∧ W₀.Δ ≠ 0 := by
  let D : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos E.a₁.pos E.a₂.pos) E.a₃.pos) E.a₄.pos)
      E.a₆.pos
  have hDQ_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  let u : ℚˣ := Units.mk0 ((D : ℚ)⁻¹) (inv_ne_zero hDQ_ne)
  have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = (D : ℚ) := by
    change ((D : ℚ)⁻¹)⁻¹ = (D : ℚ)
    exact inv_inv (D : ℚ)
  let C₀ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hdvd1 : E.a₁.den ∣ D := by
    refine ⟨E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den, ?_⟩
    dsimp [D]; ring
  have hdvd2 : E.a₂.den ∣ D := by
    refine ⟨E.a₁.den * E.a₃.den * E.a₄.den * E.a₆.den, ?_⟩
    dsimp [D]; ring
  have hdvd3 : E.a₃.den ∣ D := by
    refine ⟨E.a₁.den * E.a₂.den * E.a₄.den * E.a₆.den, ?_⟩
    dsimp [D]; ring
  have hdvd4 : E.a₄.den ∣ D := by
    refine ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₆.den, ?_⟩
    dsimp [D]; ring
  have hdvd6 : E.a₆.den ∣ D := by
    refine ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den, ?_⟩
    dsimp [D]; ring
  have hint_pow : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ D →
      ∃ z : ℤ, (z : ℚ) = (D : ℚ) ^ k * q := by
    intro q k hk ⟨m, hm⟩
    refine ⟨(D : ℤ) ^ (k - 1) * (m : ℤ) * q.num, ?_⟩
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q.pos)
    have hD_factor : (D : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hD_split : (D : ℚ) ^ k = (D : ℚ) ^ (k - 1) * ((q.den : ℚ) * (m : ℚ)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      exact (pow_succ (D : ℚ) (k - 1)).trans (congrArg ((D : ℚ) ^ (k - 1) * ·) hD_factor)
    have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
      calc (q.den : ℚ) * q
          = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
              congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
        _ = (q.num : ℚ) := mul_div_cancel₀ (q.num : ℚ) hq_ne
    push_cast
    calc (D : ℚ) ^ (k - 1) * (m : ℚ) * (q.num : ℚ)
        = (D : ℚ) ^ (k - 1) * (m : ℚ) * ((q.den : ℚ) * q) := by rw [hq_mul]
      _ = ((D : ℚ) ^ (k - 1) * ((q.den : ℚ) * (m : ℚ))) * q := by ring
      _ = (D : ℚ) ^ k * q := by rw [← hD_split]
  obtain ⟨z₁, hz₁⟩ := hint_pow E.a₁ 1 (by decide) hdvd1
  obtain ⟨z₂, hz₂⟩ := hint_pow E.a₂ 2 (by decide) hdvd2
  obtain ⟨z₃, hz₃⟩ := hint_pow E.a₃ 3 (by decide) hdvd3
  obtain ⟨z₄, hz₄⟩ := hint_pow E.a₄ 4 (by decide) hdvd4
  obtain ⟨z₆, hz₆⟩ := hint_pow E.a₆ 6 (by decide) hdvd6
  let W₀ : WeierstrassCurve ℤ := ⟨z₁, z₂, z₃, z₄, z₆⟩
  have hbc : W₀.baseChange ℚ = C₀ • E := by
    rw [WeierstrassCurve.variableChange_def]
    dsimp [W₀, C₀, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    ext <;> simp [hu_inv, hz₁, hz₂, hz₃, hz₄, hz₆]
  refine ⟨C₀, W₀, hbc, ?_⟩
  intro hW₀_zero
  have hbc_Δ : (W₀.baseChange ℚ).Δ = (W₀.Δ : ℚ) := by
    dsimp [WeierstrassCurve.baseChange]
    exact W₀.map_Δ (algebraMap ℤ ℚ)
  rw [hbc, WeierstrassCurve.variableChange_Δ, hu_inv] at hbc_Δ
  rw [hW₀_zero, Int.cast_zero] at hbc_Δ
  exact mul_ne_zero (pow_ne_zero 12 hDQ_ne) hΔ hbc_Δ

/-- **Unconditional Existence of Globally Minimal Integral Weierstrass Models over `ℤ`**:
every elliptic curve `E : WeierstrassCurve ℚ` with `E.Δ ≠ 0` admits an integral model
`W_min : WeierstrassCurve ℤ` with `W_min.Δ ≠ 0`, `ℚ`-isomorphic to `E`, satisfying
`AlpogeIsGloballyMinimal W_min`. -/
theorem exists_isGloballyMinimal_over_int
    (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) :
    ∃ (C_min : WeierstrassCurve.VariableChange ℚ) (W_min : WeierstrassCurve ℤ),
      W_min.baseChange ℚ = C_min • E ∧ W_min.Δ ≠ 0 ∧ AlpogeIsGloballyMinimal W_min := by
  obtain ⟨C₀, W₀, hW₀_bc, hW₀_Δ⟩ := exists_integral_weierstrass_model_over_rat E hΔ
  let P : ℕ → Prop := fun k =>
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E ∧ W.Δ.natAbs = k
  have hP_ex : ∃ k, P k := ⟨W₀.Δ.natAbs, C₀, W₀, hW₀_bc, rfl⟩
  obtain ⟨C_min, W_min, hmin_bc, hmin_abs⟩ := Nat.find_spec hP_ex
  have hbc_Δ : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E → W.Δ ≠ 0 := by
    intro C W hbc hzero
    have hmap : (W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
      dsimp [WeierstrassCurve.baseChange]
      exact W.map_Δ (algebraMap ℤ ℚ)
    rw [hbc, WeierstrassCurve.variableChange_Δ, hzero, Int.cast_zero] at hmap
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero C.u⁻¹)) hΔ hmap
  refine ⟨C_min, W_min, hmin_bc, hbc_Δ C_min W_min hmin_bc, ?_⟩
  intro C' W' hW'
  have hcomp : W'.baseChange ℚ = (C' * C_min) • E := by
    rw [hW', hmin_bc, mul_smul]
  have hle_nat : W_min.Δ.natAbs ≤ W'.Δ.natAbs := by
    rw [hmin_abs]
    exact Nat.find_min' hP_ex ⟨C' * C_min, W', hcomp, rfl⟩
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast hle_nat

/-! ## 5. All-prime Kodaira Type `I₀` / `I_{n+1}` exact Tate–Ogg exponents & `sizeRoot` barrier -/

private theorem padicInt_pow_dvd_iff_le_valuation {p : ℕ} [Fact p.Prime]
    {x : ℤ_[p]} (hx : x ≠ 0) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ x ↔ k ≤ x.valuation := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := right_ne_zero_of_mul hx
    rw [PadicInt.valuation_p_pow_mul k c hc]
    exact Nat.le_add_right k c.valuation
  · intro hle
    have hsplit : x.valuation = k + (x.valuation - k) := (Nat.add_sub_of_le hle).symm
    refine ⟨(PadicInt.unitCoeff hx : ℤ_[p]) * (p : ℤ_[p]) ^ (x.valuation - k), ?_⟩
    conv_lhs => rw [PadicInt.unitCoeff_spec hx, hsplit, pow_add]
    ring

/-- Under `AlpogeIsTateForm W (.typeI n)`, `W.Δ ≠ 0` and `W.Δ.valuation = n` over `ℤ_[p]` for
every prime `p`. -/
theorem isTateForm_typeI_valuation_eq {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (hTate : AlpogeIsTateForm W (.typeI n)) :
    W.Δ ≠ 0 ∧ W.Δ.valuation = n := by
  rcases hTate with ⟨hdvd, hnot_dvd, _⟩
  have hΔ_ne : W.Δ ≠ 0 := by
    intro h0
    apply hnot_dvd
    rw [h0]
    exact dvd_zero _
  have hle : n ≤ W.Δ.valuation := (padicInt_pow_dvd_iff_le_valuation hΔ_ne n).mp hdvd
  have hlt : ¬ (n + 1 ≤ W.Δ.valuation) :=
    mt (padicInt_pow_dvd_iff_le_valuation hΔ_ne (n + 1)).mpr hnot_dvd
  exact ⟨hΔ_ne, by omega⟩

/-- **Good Reduction (`KodairaSymbol.typeI 0`) Exact Tate–Ogg Conductor Exponent Law**:
for every prime `p` (`p = 2, 3` included), if `E : WeierstrassCurve ℚ_[p]` admits a model
`W : WeierstrassCurve ℤ_[p]` satisfying `AlpogeIsTateForm W (.typeI 0)`, then `0 ∈ alpogeOggValues E`
and `alpogeConductorExponent E = 0`. -/
theorem isTateForm_typeI_zero_conductorExponent_eq_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p])
    (hmod : AlpogeIsModelOf W E) (hTate : AlpogeIsTateForm W (.typeI 0)) :
    0 ∈ alpogeOggValues E ∧ alpogeConductorExponent E = 0 := by
  obtain ⟨_, hval⟩ := isTateForm_typeI_valuation_eq W 0 hTate
  have hmem : 0 ∈ alpogeOggValues E :=
    ⟨W, .typeI 0, hmod, hTate, by simp [AlpogeKodairaSymbol.componentCount, hval]⟩
  exact ⟨hmem, Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)⟩

/-- **Multiplicative Reduction (`KodairaSymbol.typeI (n + 1)`) Exact Tate–Ogg Exponent Law**:
for every prime `p` and every `n : ℕ`, any model `W : WeierstrassCurve ℤ_[p]` of `E` satisfying
`AlpogeIsTateForm W (.typeI (n + 1))` contributes exact Ogg value `1 ∈ alpogeOggValues E` and
forces `alpogeConductorExponent E ≤ 1`. -/
theorem isTateForm_typeI_succ_ogg_eq_one {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) (n : ℕ)
    (hmod : AlpogeIsModelOf W E) (hTate : AlpogeIsTateForm W (.typeI (n + 1))) :
    1 ∈ alpogeOggValues E ∧ alpogeConductorExponent E ≤ 1 := by
  obtain ⟨_, hval⟩ := isTateForm_typeI_valuation_eq W (n + 1) hTate
  have hcomp : (AlpogeKodairaSymbol.typeI (n + 1)).componentCount = n + 1 :=
    Nat.max_eq_left (by omega : 1 ≤ n + 1)
  have hmem : 1 ∈ alpogeOggValues E :=
    ⟨W, .typeI (n + 1), hmod, hTate, by rw [hcomp, hval]; omega⟩
  exact ⟨hmem, Nat.sInf_le hmem⟩

/-- **Sharp `ε = 1 / 5` `sizeRoot` Degeneracy Barrier**:
at the unshifted threshold `ε = 1 / 5`, the denominator `2 * (1 - 5 * ε)` in `alpogeSizeRoot`
vanishes (`1 / 0 = 0` in `ℝ`), collapsing `alpogeSizeRoot (1 / 5) K N = 6` independently of both
the constant `K` and the conductor `N` (whereas every `n : ℕ` with Alpöge's `n + 5` shift keeps
`2 * (1 - 5 * (1 / ((n + 5 : ℕ) + 1 : ℝ))) > 0`). -/
theorem alpogeSizeRoot_degenerate_at_one_fifth (K : ℝ) (N : ℕ) :
    alpogeSizeRoot (1 / 5) K N = 6 := by
  unfold alpogeSizeRoot
  have hden : (1 : ℝ) / (2 * (1 - 5 * (1 / 5 : ℝ))) = 0 := by norm_num
  rw [hden, Real.rpow_zero, mul_one]

/-- Strict positivity of the `sizeRoot` exponent denominator across all `n : ℕ` under Alpöge's
`n + 5` shift (`ε = 1 / ((n + 5) + 1) ≤ 1 / 6 < 1 / 5`). -/
theorem alpogeSizeRoot_denom_pos_shifted (n : ℕ) :
    0 < 2 * (1 - 5 * (1 / (((n + 5 : ℕ) : ℝ) + 1))) := by
  have hd_ge6 : (6 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv_le : 5 * (1 / (((n + 5 : ℕ) : ℝ) + 1)) ≤ 5 / 6 := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_ge6
  linarith

end TruthMines.SzpiroAndSharpMordellCollapses
