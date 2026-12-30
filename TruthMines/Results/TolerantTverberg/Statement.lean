module

public import TruthMines.Core.Geometry.TolerantPartition

/-!
# Statements for Universal Lower Bound for Tolerant Tverberg Numbers

Declares `Claim.*` matching the headline theorems of `Main.lean` verbatim, reusing
`HasTolerantTverbergPartition` and `tolerantTverbergThreshold` from
`TruthMines.Core.Geometry.TolerantPartition`.
-/

@[expose] public section

namespace TruthMines.Results.TolerantTverberg

open TruthMines.Core.Geometry.TolerantTverberg

/-- Universal counterexample existence: for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`, there exists
a finite set of `parts * (tol + dim + 1) - (dim - 1)` distinct points in `ℝ^dim` with no
`tol`-tolerant `parts`-part Tverberg partition. -/
def Claim.exists_no_tolerant_tverberg_partition : Prop :=
  ∀ (dim parts tol : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    ∃ pts : Finset (Fin dim → ℝ),
      pts.card = parts * (tol + dim + 1) - (dim - 1) ∧
      ¬ HasTolerantTverbergPartition dim parts tol pts

/-- Universal tolerant Tverberg threshold lower bound (in `ℕ`): any cardinality `targetCard`
guaranteeing a `tol`-tolerant `parts`-part Tverberg partition for all `targetCard`-point subsets of
`ℝ^dim` (`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`) satisfies
`parts * (tol + dim + 1) - (dim - 2) ≤ targetCard`. -/
def Claim.tolerant_tverberg_threshold_lower_bound : Prop :=
  ∀ (dim parts tol targetCard : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    (∀ pts : Finset (Fin dim → ℝ),
      pts.card = targetCard → HasTolerantTverbergPartition dim parts tol pts) →
    parts * (tol + dim + 1) - (dim - 2) ≤ targetCard

/-- Universal tolerant Tverberg threshold lower bound (in `ENat`):
`N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)` for all `dim ≥ 2`, `parts ≥ 3`,
`tol ≥ 1`. -/
def Claim.tolerantTverbergThreshold_ge : Prop :=
  ∀ (dim parts tol : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    ((parts * (tol + dim + 1) - (dim - 2) : ℕ) : ENat) ≤
      tolerantTverbergThreshold dim parts tol

/-- Planar threshold lower bound: `N(2, parts, tol) ≥ parts * (tol + 3)` for all `parts ≥ 3`,
`tol ≥ 1`. -/
def Claim.planar_tolerantTverbergThreshold_ge : Prop :=
  ∀ (parts tol : ℕ), 3 ≤ parts → 1 ≤ tol →
    ((parts * (tol + 3) : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 parts tol

/-- Flagship planar bound `N(2, 3, 1) ≥ 12`. -/
def Claim.planar_triple_unit_tolerance_lower_bound : Prop :=
  ((12 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 1

/-- Flagship spatial bound `N(3, 3, 1) ≥ 14`. -/
def Claim.spatial_triple_unit_tolerance_lower_bound : Prop :=
  ((14 : ℕ) : ENat) ≤ tolerantTverbergThreshold 3 3 1

/-- Flagship planar 4-part bound `N(2, 4, 1) ≥ 16`. -/
def Claim.planar_quadruple_unit_tolerance_lower_bound : Prop :=
  ((16 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 4 1

/-- Flagship planar double-tolerance bound `N(2, 3, 2) ≥ 15`. -/
def Claim.planar_triple_double_tolerance_lower_bound : Prop :=
  ((15 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 2

/-- Strict improvement over Soberón's lower bound `parts * (tol + dim / 2 + 1)` for all
`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`. -/
def Claim.universal_bound_strictly_improves_soberon : Prop :=
  ∀ (dim parts tol : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    parts * (tol + dim / 2 + 1) < parts * (tol + dim + 1) - (dim - 2)

/-- Strict improvement over Bereg–Haghpanah's planar lower bound
`parts * (tol + 2) + min tol (parts / 2)` for all `parts ≥ 3`, `tol ≥ 1`. -/
def Claim.planar_bound_strictly_improves_bereg_haghpanah : Prop :=
  ∀ (parts tol : ℕ), 3 ≤ parts → 1 ≤ tol →
    parts * (tol + 2) + min tol (parts / 2) < parts * (tol + 3)

/-- Strict improvement over lifted Mulzer–Stein bounds `parts * (tol + dim + 1) - dim` for all
`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`. -/
def Claim.universal_bound_strictly_improves_mulzer_stein_lifted : Prop :=
  ∀ (dim parts tol : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    parts * (tol + dim + 1) - dim < parts * (tol + dim + 1) - (dim - 2)

end TruthMines.Results.TolerantTverberg
