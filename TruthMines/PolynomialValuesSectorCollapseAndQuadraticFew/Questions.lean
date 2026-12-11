import TruthMines.Frontier
import TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew.QuadraticReciprocityAndDiscriminantObstructions
import TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew.ParabolicSectorDensityAndAnySectorCollapse
import TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew.QuadraticFewIfBelowEllipticReduction

/-!
# Named Questions and Reduced Frontier for `PolynomialValues`: `AnySector → SectorPacking` Collapse, Exact Parabolic Slopes, Higher-Degree Cone Barriers, and Quadratic `FewIfBelow` Norm-Form Reduction

Registers:
1. The unconditional degree-`≤ 2` `SectorPacking` resolution, exact Diophantine slope formula
   `α = (r₀ p²) / (1 + r₀ p m)`, and the cross-clause collapse
   `AnySector.DegreeTwo → SectorPacking` (`Sectors ↔ AnySector.DegreeTwo`,
   `PolynomialValuesStatement ↔ FewIfBelow ∧ AnySector.DegreeTwo`);
2. The all-degree `d ≥ 3` homogeneous top-part cone-positivity and cone-vanishing barrier on
   `SectorPacking`;
3. Unconditional hyperbolic unboundedness (`Δ > 0`), unconditional parabolic `LandauFew` resolution
   (`Δ = 0`), and the exact equivalence reducing degree-`≤ 2` `FewIfBelow` to `NormFormLandauFew`
   (`u² + D v²`, `1 ≤ D`);
4. The resulting reduced two-clause open frontier `FewIfBelow ∧ AnySector.DegreeTwo`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew

open MvPolynomial

/-- **Exact Parabolic Sector-Slope Formula, Unconditional Degree-`≤ 2` `SectorPacking`, and
`AnySector.DegreeTwo → SectorPacking` Collapse**:
Every polynomial `f` of total degree `≤ 2` bijecting `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` (`0 < α`)
onto `ℕ` has `f.totalDegree = 2`, rational slope (`¬ Irrational α`), and satisfies
`α = (r₀ * p²) / (1 + r₀ * p * m)` for integers `1 ≤ r₀`, `1 ≤ p`, `p.Coprime m`; consequently
`AnySector.DegreeTwo` unconditionally implies `SectorPacking`, `Sectors ↔ AnySector.DegreeTwo`, and
`PolynomialValuesStatement ↔ FewIfBelow ∧ AnySector.DegreeTwo`. -/
@[open_question, search_keys "PolynomialValues" "SectorPacking" "AnySector DegreeTwo" "Lew Rosenberg" "sector collapse"]
def ParabolicSectorSlopeAndDegreeTwoCollapse : Prop :=
  (∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α → f.totalDegree ≤ 2 →
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ)) →
      f.totalDegree = 2 ∧
      ∃ r₀ p m : ℕ, 1 ≤ r₀ ∧ 1 ≤ p ∧ p.Coprime m ∧
        α = ((r₀ * p ^ 2 : ℕ) : ℝ) / ((1 + r₀ * p * m : ℕ) : ℝ)) ∧
  (Arithmetic.Deduction.AnySector.DegreeTwo →
    Arithmetic.Deduction.SectorPacking.SectorPacking) ∧
  (Sectors ↔ Arithmetic.Deduction.AnySector.DegreeTwo) ∧
  (PolynomialValuesStatement ↔
    Arithmetic.Deduction.BinaryValues.FewIfBelow ∧
      Arithmetic.Deduction.AnySector.DegreeTwo)

theorem parabolicSectorSlopeAndDegreeTwoCollapse_proved :
    ParabolicSectorSlopeAndDegreeTwoCollapse :=
  ⟨fun _ _ hα hdeg hbij => parabolic_sector_exact_slope hα hdeg hbij,
    anySector_degreeTwo_implies_sectorPacking,
    polynomialValues_sectors_iff_anySector_degreeTwo,
    polynomialValuesStatement_iff_fewIfBelow_and_degreeTwo⟩

/-- **All-Degree `d ≥ 3` Homogeneous Top-Part Cone-Positivity and Cone-Vanishing Barrier**:
Whenever `0 < α` and `f : MvPolynomial (Fin 2) ℝ` of total degree `d ≥ 3` bijects `sectorSet α`
onto `ℕ`, its degree-`d` homogeneous ray polynomial `topRayPoly f f.totalDegree` is non-negative
across `[0, α]` and must vanish at some ray slope `θ₀ ∈ [0, α]`. -/
@[open_question, search_keys "PolynomialValues" "SectorPacking" "higher degree cone barrier" "topRayPoly"]
def HigherDegreeSectorConeVanishingBarrier : Prop :=
  ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α → 3 ≤ f.totalDegree →
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ)) →
      (∀ θ ∈ Set.Icc 0 α, 0 ≤ topRayPoly f f.totalDegree θ) ∧
        (∃ θ₀ ∈ Set.Icc 0 α, topRayPoly f f.totalDegree θ₀ = 0)

theorem higherDegreeSectorConeVanishingBarrier_proved :
    HigherDegreeSectorConeVanishingBarrier :=
  fun _ f hα hd hbij => higher_degree_sectorPacking_forces_cone_zero hα f hd hbij

/-- **Hyperbolic Unboundedness, Parabolic `LandauFew` Resolution, and Exact Reduction of
Degree-`≤ 2` `FewIfBelow` to Canonical Elliptic Norm Forms `u² + D v²`**:
Every `f : BinaryPolynomial` of total degree `≤ 2` with `B² - 4 A C > 0` fails `BddBelow` on
`ℤ × ℤ`, every bounded-below `f` of total degree `≤ 2` with `B² - 4 A C = 0` satisfies
`LandauFew f`, and `FewIfBelow` restricted to `f.totalDegree ≤ 2` is unconditionally equivalent
(`↔`) to `NormFormLandauFew`. -/
@[open_question, search_keys "PolynomialValues" "FewIfBelow" "LandauFew" "NormFormLandauFew" "binary quadratic"]
def QuadraticFewIfBelowEllipticNormFormReduction : Prop :=
  (∀ f : Arithmetic.Deduction.BinaryValues.BinaryPolynomial,
    f.totalDegree ≤ 2 →
    0 < f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
      4 * f.coeff (Finsupp.single 0 2) * f.coeff (Finsupp.single 1 2) →
    ¬ BddBelow (Set.range (Arithmetic.Deduction.BinaryValues.integerEvaluation f))) ∧
  (∀ f : Arithmetic.Deduction.BinaryValues.BinaryPolynomial,
    f.totalDegree ≤ 2 →
    f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
      4 * f.coeff (Finsupp.single 0 2) * f.coeff (Finsupp.single 1 2) = 0 →
    BddBelow (Set.range (Arithmetic.Deduction.BinaryValues.integerEvaluation f)) →
    Arithmetic.Deduction.BinaryValues.LandauFew f) ∧
  ((∀ f : Arithmetic.Deduction.BinaryValues.BinaryPolynomial,
    f.totalDegree ≤ 2 →
    BddBelow (Set.range (Arithmetic.Deduction.BinaryValues.integerEvaluation f)) →
    Arithmetic.Deduction.BinaryValues.LandauFew f) ↔ NormFormLandauFew)

theorem quadraticFewIfBelowEllipticNormFormReduction_proved :
    QuadraticFewIfBelowEllipticNormFormReduction :=
  ⟨not_bddBelow_integerEvaluation_of_pos_discriminant,
    fewIfBelow_of_parabolic_quadratic,
    fewIfBelow_totalDegree_le_two_iff_normFormLandauFew⟩

/-- **Reduced Two-Clause Open Frontier of Alpöge's `PolynomialValues.Statement` (`2026-12-07`)**:
Does `FewIfBelow ∧ AnySector.DegreeTwo` (proved above to be unconditionally equivalent to the full
three-clause `PolynomialValuesStatement`, with `SectorPacking` eliminated) hold unconditionally? -/
@[open_question, search_keys "PolynomialValues" "FewIfBelow" "AnySector DegreeTwo" "Alpoge 2026"]
def PolynomialValuesTwoClauseReducedFrontierQuestion : Prop :=
  Arithmetic.Deduction.BinaryValues.FewIfBelow ∧
    Arithmetic.Deduction.AnySector.DegreeTwo

end TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew
