import TruthMines.Frontier
import TruthMines.TolerantTverberg.Main

/-!
# Named Questions and Frontier for Tolerant Tverberg Numbers

This module registers our formally proved universal lower bound for tolerant Tverberg numbers,

  `N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)`

for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1` (with planar base `N(2, parts, tol) ≥ parts * (tol + 3)`
and flagship cases `N(2, 3, 1) ≥ 12`, `N(3, 3, 1) ≥ 14`, `N(2, 4, 1) ≥ 16`, `N(2, 3, 2) ≥ 15`),
together with the next sharp open questions in the same line of research.
-/

set_option autoImplicit false

namespace TruthMines.TolerantTverberg

/-! ## Settled questions -/

/-- **Universal Tolerant Tverberg Lower Bound**: for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`,
every `tol`-tolerant `parts`-part Tverberg threshold satisfies
`N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)`, strictly improving Soberón's lower
bound, Bereg–Haghpanah's planar lower bound, and lifted Mulzer–Stein bounds simultaneously. -/
@[open_question, search_keys "tolerant Tverberg" "Soberon" "Bereg Haghpanah" "Mulzer Stein" "lower bound" "Tverberg partition"]
def UniversalTolerantTverbergLowerBound : Prop :=
  ∀ (dim parts tol : ℕ), 2 ≤ dim → 3 ≤ parts → 1 ≤ tol →
    ((parts * (tol + dim + 1) - (dim - 2) : ℕ) : ENat) ≤
      tolerantTverbergThreshold dim parts tol

/-- Unconditional formal proof of `UniversalTolerantTverbergLowerBound`. -/
theorem universalTolerantTverbergLowerBound_proved : UniversalTolerantTverbergLowerBound :=
  fun dim parts tol hDim hParts hTol => tolerantTverbergThreshold_ge dim parts tol hDim hParts hTol

/-- **Planar Unit-Tolerance Triple Tverberg Lower Bound (`N(2, 3, 1) ≥ 12`)**:
there exists an 11-point finite subset of `ℝ^2` admitting no 1-tolerant 3-part Tverberg partition,
hence `12 ≤ tolerantTverbergThreshold 2 3 1`. -/
@[open_question, search_keys "tolerant Tverberg" "N(2,3,1)" "12" "regular pentagon" "Bereg Haghpanah"]
def PlanarTripleUnitTolerantTverbergLowerBound : Prop :=
  ((12 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 1

/-- Unconditional formal proof of `PlanarTripleUnitTolerantTverbergLowerBound`. -/
theorem planarTripleUnitTolerantTverbergLowerBound_proved :
    PlanarTripleUnitTolerantTverbergLowerBound :=
  planar_triple_unit_tolerance_lower_bound

/-! ## Open next questions in the vein -/

/-- **Exact Planar Unit-Tolerance Triple Tverberg Number**:
Does `N(2, 3, 1)` equal `12` (closing the remaining gap `12 ≤ N(2, 3, 1) ≤ 13`)? -/
@[open_question, search_keys "tolerant Tverberg" "N(2,3,1)" "exact value" "12" "13"]
def ExactPlanarTripleUnitTolerantTverbergNumber : Prop :=
  tolerantTverbergThreshold 2 3 1 = (12 : ℕ)

/-- **Exact Spatial Unit-Tolerance Triple Tverberg Number**:
Does `N(3, 3, 1)` equal `14` (within the current bracket `14 ≤ N(3, 3, 1) ≤ 17`)? -/
@[open_question, search_keys "tolerant Tverberg" "N(3,3,1)" "spatial" "14" "17"]
def ExactSpatialTripleUnitTolerantTverbergNumber : Prop :=
  tolerantTverbergThreshold 3 3 1 = (14 : ℕ)

/-- **Exact Planar Quadruple Unit-Tolerance Tverberg Number**:
Does `N(2, 4, 1)` equal `16` (within the current bracket `16 ≤ N(2, 4, 1) ≤ 19`)? -/
@[open_question, search_keys "tolerant Tverberg" "N(2,4,1)" "planar" "16" "19"]
def ExactPlanarQuadrupleUnitTolerantTverbergNumber : Prop :=
  tolerantTverbergThreshold 2 4 1 = (16 : ℕ)

/-- **Exact Planar Triple Double-Tolerance Tverberg Number**:
Does `N(2, 3, 2)` equal `15` (within the current bracket `15 ≤ N(2, 3, 2) ≤ 19`)? -/
@[open_question, search_keys "tolerant Tverberg" "N(2,3,2)" "planar" "15" "19"]
def ExactPlanarTripleDoubleTolerantTverbergNumber : Prop :=
  tolerantTverbergThreshold 2 3 2 = (15 : ℕ)

end TruthMines.TolerantTverberg
