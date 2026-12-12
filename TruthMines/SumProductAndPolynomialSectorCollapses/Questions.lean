import TruthMines.Frontier
import TruthMines.SumProductAndPolynomialSectorCollapses.ErdosSzemerediManyFoldCollapse
import TruthMines.SumProductAndPolynomialSectorCollapses.PolynomialValuesQuadraticAndCompositionBounds

/-!
# Named Questions and Frontier for Number-Field Erdős–Szemerédi `ManyTerms` Collapse and Binary Polynomial Sector & Composition Bounds

Registers the unconditional all-`h ≥ 2` deduction `ThreeSets → ManyTerms` (collapsing
`ErdosSzemeredi.Statement` without weakening to `ThreeSets`), the exponential-in-`h` lower bound on
`ManyFoldWith` schedules, half-integrality of degree-`≤ 2` sector polynomials, the Lew–Rosenberg
rational sector family `α = u ^ 2 / (u + 1)`, the split-hyperbolic sector non-injectivity barrier,
and unconditional `LandauFew` bounds for degree-`≥ 2` univariate compositions, alongside the two
underlying open Alpöge frontier statements (`ErdosSzemeredi.lean` and `PolynomialValues.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumProductAndPolynomialSectorCollapses

open MvPolynomial

/-- **Exact Non-Weakening 2-to-1 Collapse of `ErdosSzemeredi.Statement` (`ThreeSets → ManyTerms`)**:
For every threshold schedule `N₀ : ℕ → ℕ → ℕ`, `SumProductWith N₀` unconditionally implies
`ManyFoldWith (manyFoldFromSumProduct N₀)` across all `h ≥ 2` via a 2D `(k, l)` grid walk,
`ThreeSets` unconditionally implies `ManyTerms`, and `ErdosSzemerediStatement` is logically
equivalent to `ThreeSets` alone, while every valid `ManyFoldWith c` schedule satisfies
`2 ^ (h - 1 / (n + 1)) ≤ c h d n * (h + 1)` (`2 ≤ h`, `1 ≤ d`). -/
@[open_question, search_keys "ErdosSzemeredi" "ThreeSets" "ManyTerms" "ManyFoldWith" "sum product collapse"]
def ErdosSzemerediAllFoldDeductionAndCollapse : Prop :=
  (∀ N₀ : ℕ → ℕ → ℕ, SumProductWith N₀ → ManyFoldWith (manyFoldFromSumProduct N₀)) ∧
  (ErdosSzemerediStatement ↔ ThreeSets) ∧
  (∀ c : ℕ → ℕ → ℕ → ℕ, ManyFoldWith c →
    ∀ h d n : ℕ, 2 ≤ h → 1 ≤ d →
      (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (c h d n : ℝ) * ((h : ℝ) + 1))

theorem erdosSzemerediAllFoldDeductionAndCollapse_proved :
    ErdosSzemerediAllFoldDeductionAndCollapse :=
  ⟨fun _ hSP => sumProductWith_implies_manyFoldWith hSP,
    erdosSzemerediStatement_iff_threeSets,
    fun _ hMF _ _ n hh hd => manyFoldWith_const_lower_bound hMF hh hd n⟩

/-- **Half-Integrality of Quadratic Sector Polynomials & Lew–Rosenberg Non-Integer Rational Family**:
Every degree-`≤ 2` polynomial bijecting `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` (`0 < α`) onto
`Set.range (Nat.cast : ℕ → ℝ)` has rational half-integral coefficients, and for every `u ≥ 1`
`lewRosenbergPoly u` realizes `SectorPacking` at `α = u ^ 2 / (u + 1)` (which for all `u ≥ 2` is
neither an integer nor the reciprocal `1 / m` of a natural number). -/
@[open_question, search_keys "PolynomialValues" "SectorPacking" "Lew Rosenberg" "rational sector bijection"]
def QuadraticSectorHalfIntegralityAndLewRosenbergFamily : Prop :=
  (∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α → f.totalDegree ≤ 2 →
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
      ∀ m : Fin 2 →₀ ℕ, ∃ q : ℚ, f.coeff m = (q : ℝ)) ∧
  (∀ u : ℕ, 1 ≤ u →
    0 < ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ∧
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] (lewRosenbergPoly u))
      {z | (z.2 : ℝ) ≤ ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) * z.1}
      (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (lewRosenbergPoly u).totalDegree = 2 ∧
    ¬ Irrational ((u : ℝ) ^ 2 / ((u : ℝ) + 1))) ∧
  (∀ u : ℕ, 2 ≤ u →
    (∀ k : ℤ, ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ≠ (k : ℝ)) ∧
    (∀ m : ℕ, ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ≠ 1 / (m : ℝ)))

theorem quadraticSectorHalfIntegralityAndLewRosenbergFamily_proved :
    QuadraticSectorHalfIntegralityAndLewRosenbergFamily :=
  ⟨fun _ _ hα hdeg hbij => sector_quadratic_coeffs_rat hα hdeg hbij,
    fun _ hu => sectorPacking_lewRosenberg_family hu,
    fun _ hu => not_int_and_not_inv_nat_of_two_le hu⟩

/-- **Split-Hyperbolic Sector Non-Injectivity Barrier & Degree-`≥ 2` Composition `LandauFew` Bound**:
For every `0 < α`, `1 ≤ u`, `a ≠ 0`, and `c : ℝ`, `splitHyperbolicPoly u a c` fails `Set.InjOn` on
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` with arbitrarily large lattice collisions, while for every
`h : MvPolynomial (Fin 2) ℤ` and `P : Polynomial ℚ` with `2 ≤ P.natDegree`, the composition
`Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P` unconditionally satisfies `LandauFew`. -/
@[open_question, search_keys "PolynomialValues" "LandauFew" "FewIfBelow" "split hyperbolic barrier"]
def SplitHyperbolicSectorBarrierAndCompositionLandauFew : Prop :=
  (∀ (α : ℝ) (u : ℕ) (a c : ℝ), 0 < α → 1 ≤ u → a ≠ 0 →
    ¬ Set.InjOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] (splitHyperbolicPoly u a c))
      {z | (z.2 : ℝ) ≤ α * z.1}) ∧
  (∀ (h : MvPolynomial (Fin 2) ℤ) (P : Polynomial ℚ), 2 ≤ P.natDegree →
    LandauFew (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P))

theorem splitHyperbolicSectorBarrierAndCompositionLandauFew_proved :
    SplitHyperbolicSectorBarrierAndCompositionLandauFew :=
  ⟨fun _ _ _ c hα hu ha => (not_injOn_sector_of_split_hyperbolic hα hu ha c).2,
    fun h P hP => landauFew_of_aeval_degree_ge_two h P hP⟩

/-- **Open Frontier — Alpöge's `ErdosSzemeredi.ThreeSets` (`2026-12-07`)**:
Does `ThreeSets` (shown above to be logically equivalent to the full `ErdosSzemeredi.Statement`)
hold unconditionally across all number fields? -/
@[open_question, search_keys "ErdosSzemeredi" "ThreeSets" "Alpoge 2026" "number field sum product"]
def AlpogeErdosSzemerediThreeSetsQuestion : Prop :=
  ThreeSets

/-- **Open Frontier — Alpöge's `PolynomialValues.Statement` (`2026-12-07`)**:
Does `PolynomialValuesStatement` (`FewIfBelow ∧ DegreeTwo ∧ SectorPacking`) hold unconditionally? -/
@[open_question, search_keys "PolynomialValues" "FewIfBelow" "SectorPacking" "Alpoge 2026"]
def AlpogePolynomialValuesFrontierQuestion : Prop :=
  PolynomialValuesStatement

end TruthMines.SumProductAndPolynomialSectorCollapses
