import TruthMines.Frontier
import TruthMines.UnitDistanceDensity9D.BesselDualBarrier

/-!
# Named Questions and Frontier for 9D Unit-Distance-Avoiding Density, Chromatic Number, and Hypermetrics

Registers in `#frontier`:
1. The exact closed-form two-Bessel-root upper bound `unitDistanceSupremeDensity ≤ besselDualOpt`
   (`m₁(ℝ⁹) ≤ B₉* = 0.0028018681354618317...`),
2. The certified rational world-record upper bound `unitDistanceSupremeDensity < 14009341 / 5000000000`
   (`= 0.0028018682 < 14009487 / 5000000000 = 0.0028018974`, strictly improving James Davies's
   October 8, 2026 bound, `arXiv:2610.12301v1`, Table 1),
3. The measurable chromatic number lower bound `357 ≤ measurableChromaticNumber` (`χ_m(ℝ⁹) ≥ 357`),
4. The unconditional resolution of Carson Crocker's October 2026 `d = 9` hypermetric-insensitivity
   conjecture (`doi:10.5281/zenodo.23452776`, §5 / `LIMITATIONS.md` §6): `besselDualOpt` is the exact
   minimum objective across all radial + arbitrary-arity pure planar integer hypermetric duals,
together with open follow-up questions (`m₁(ℝ⁹) < 1 / 357` for `χ_m(ℝ⁹) ≥ 358`, and
`m₁(ℝ⁹) ≤ 1 / 1000` toward the `Λ₉` half-radius ball-packing lower bound).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity9D

open MeasureTheory

/-! ## Settled questions -/

/-- **Closed-Form Two-Bessel-Root Upper Bound on `m₁(ℝ⁹)` (`unitDistanceSupremeDensity ≤ B₉*`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁹` is at most `besselDualOpt` (`B₉* ≈ 0.00280186813546`), governed by the first two positive
zeros `firstBesselRoot9D` and `secondBesselRoot9D` of `Ω₁₁`. -/
@[open_question, search_keys "unit-distance-avoiding sets R^9 upper density" "m_1(R^9)" "besselDualOpt" "0.0028018682"]
def UnitDistanceDensity9DBesselOptimumBound : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

theorem unitDistanceDensity9DBesselOptimumBound_proved :
    UnitDistanceDensity9DBesselOptimumBound :=
  unitDistanceSupremeDensity_le_besselDualOpt

/-- **Certified Rational World-Record Upper Bound `m₁(ℝ⁹) < 14009341 / 5000000000 = 0.0028018682`**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁹` is strictly below `14009341 / 5000000000` (`< 14009487 / 5000000000 = 0.0028018974`, strictly
improving James Davies's October 2026 bound, `arXiv:2610.12301v1`, Table 1). -/
@[open_question, search_keys "unit-distance-avoiding density R^9" "14009341/5000000000" "0.0028018974" "Davies 2610.12301"]
def UnitDistanceDensity9DBelowRationalRecord : Prop :=
  unitDistanceSupremeDensity < (14009341 : ℝ) / 5000000000

theorem unitDistanceDensity9DBelowRationalRecord_proved :
    UnitDistanceDensity9DBelowRationalRecord :=
  unitDistanceSupremeDensity_lt_rational

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁹) ≥ 357`**:
Every proper Lebesgue-measurable unit-distance-avoiding coloring of nine-dimensional Euclidean
space requires at least `357` colors. -/
@[open_question, search_keys "measurable chromatic number of R^9" "chi_m(R^9) >= 357" "Hadwiger-Nelson 9D"]
def MeasurableChromaticNumber9DAtLeastThreeFiveSeven : Prop :=
  357 ≤ measurableChromaticNumber

theorem measurableChromaticNumber9DAtLeastThreeFiveSeven_proved :
    MeasurableChromaticNumber9DAtLeastThreeFiveSeven :=
  measurableChromaticNumber_ge_three_five_seven

/-- **All-Arity Pure Hypermetric Insensitivity at `d = 9` (Resolution of Crocker 2026)**:
`besselDualOpt` (`> 28018681 / 10¹⁰ > 1 / 357`) is the exact minimum objective value across all
9D radial-derivative dual profiles augmented by arbitrary finite lists of pure planar integer
hypermetric cuts (`∑ i, C.b i = 1`, of arbitrary arity `C.arity : ℕ`). -/
@[open_question, search_keys "Crocker 2026 hypermetric conjecture d=9" "Bessel dual barrier R^9" "Bachoc Passuello Thiery hypermetric R^9"]
def AllArityHypermetricInsensitivity9D : Prop :=
  IsLeast
    {B : ℝ | ∃ (c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut),
      (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
      1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0 ∧
      ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t}
    besselDualOpt

theorem allArityHypermetricInsensitivity9D_proved :
    AllArityHypermetricInsensitivity9D :=
  isLeast_pureHypermetricDual_besselDualOpt

/-! ## Open next questions in the vein -/

/-- **Crossing the 358-Coloring Measurable Density Threshold `m₁(ℝ⁹) < 1 / 357`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁹` satisfy `m₁(ℝ⁹) < 1 / 357` (`≈ 0.0028011204`), which by Davies's measurable chromatic theorem
(`χ(ℚ⁹) = χ(ℝ⁹) = χ_m(ℝ⁹)`, `arXiv:2610.12301`) would prove `χ(ℝ⁹) ≥ 358`? By
`AllArityHypermetricInsensitivity9D` and the DNN / `BQP₃` / kissing-shell barriers in
`BesselDualBarrier.lean`, crossing `B₉* ≈ 0.0028018681` requires non-pure-hypermetric `m ≥ 4`
polyhedral facets (such as off-origin `k`-gonal or clique-web facets) or higher-order tensor
constraints violating `dualNormCorr`. -/
@[open_question, search_keys "measurable chromatic number of R^9" "m_1(R^9) < 1/357" "chi(R^9) >= 358"]
def UnitDistanceDensity9DStrictlyBelowOneDivThreeFiveSeven : Prop :=
  unitDistanceSupremeDensity < 1 / 357

/-- **Closing the Gap Toward the `Λ₉` Half-Radius Ball-Packing Lower Bound (`m₁(ℝ⁹) ≤ 1 / 1000`)**:
Placing open balls of radius `1 / 2` at twice a minimal-distance-`1` copy of the nine-dimensional
laminated lattice `Λ₉` achieves unit-distance-avoiding density `2⁻⁹ Δ₉(Λ₉) = √2 π⁴ / 483840 ≈
0.00028472`. Does `m₁(ℝ⁹) ≤ 1 / 1000` (`= 0.001`) hold? -/
@[open_question, search_keys "Lambda_9 laminated lattice ball packing R^9" "m_1(R^9) <= 1/1000" "measurable independence ratio R^9"]
def UnitDistanceDensity9DAtMostOneDivOneThousand : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 1000

end TruthMines.UnitDistanceDensity9D
