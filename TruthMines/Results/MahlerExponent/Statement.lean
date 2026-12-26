module

public import TruthMines.Results.MahlerCount.Statement
public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Basic

/-!
# Statement for the Growth Exponent of Bounded Mahler Measure Polynomials

States that for every fixed `T ≥ 1` and every positive integer `m`, the doubly
logarithmic growth exponent of both the sublevel set `upTo D T` and the exact
level set `level D m` is `1/2`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.MahlerExponent

open Filter Real Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount
open scoped Topology

/-- The exact-degree, exact-measure count in Dubickas (2024). -/
def level (D m : ℕ) : Set (Polynomial ℤ) :=
  {p | p.natDegree = D ∧ (overC p).mahlerMeasure = m}

/-! ## Claims -/

/-- Every fixed sublevel set, including all signs and multiplicities,
has log cardinality `D^(1/2+o(1))` as the degree bound `D` grows. -/
def Claim.growth_exponent : Prop :=
  ∀ (T : ℝ), 1 ≤ T →
    Tendsto (fun D : ℕ => log (log ((upTo D T).ncard : ℝ)) / log D) atTop (𝓝 (1 / 2))

/-- The same exponent holds for degree exactly `D` and measure exactly `m`. -/
def Claim.level_exponent : Prop :=
  ∀ (m : ℕ), 0 < m →
    Tendsto (fun D : ℕ => log (log ((level D m).ncard : ℝ)) / log D) atTop (𝓝 (1 / 2))

end TruthMines.Results.MahlerExponent
