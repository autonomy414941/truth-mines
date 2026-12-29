module

public import TruthMines.Results.TolerantTverberg.Statement
import TruthMines.Results.TolerantTverberg.Main

/-!
# Proofs for Universal Lower Bound for Tolerant Tverberg Numbers

Proves every `Claim.*` in `Statement.lean` by delegating to the migrated theorems in `Main.lean`.
-/

namespace TruthMines.Results.TolerantTverberg

/-- Universal counterexample existence. -/
public theorem exists_no_tolerant_tverberg_partition :
    Claim.exists_no_tolerant_tverberg_partition :=
  TruthMines.TolerantTverberg.exists_no_tolerant_tverberg_partition

/-- Universal tolerant Tverberg threshold lower bound (in `ℕ`). -/
public theorem tolerant_tverberg_threshold_lower_bound :
    Claim.tolerant_tverberg_threshold_lower_bound :=
  TruthMines.TolerantTverberg.tolerant_tverberg_threshold_lower_bound

/-- Universal tolerant Tverberg threshold lower bound (in `ENat`). -/
public theorem tolerantTverbergThreshold_ge : Claim.tolerantTverbergThreshold_ge :=
  TruthMines.TolerantTverberg.tolerantTverbergThreshold_ge

/-- Planar threshold lower bound. -/
public theorem planar_tolerantTverbergThreshold_ge : Claim.planar_tolerantTverbergThreshold_ge :=
  TruthMines.TolerantTverberg.planar_tolerantTverbergThreshold_ge

/-- Flagship planar bound `N(2, 3, 1) ≥ 12`. -/
public theorem planar_triple_unit_tolerance_lower_bound :
    Claim.planar_triple_unit_tolerance_lower_bound :=
  TruthMines.TolerantTverberg.planar_triple_unit_tolerance_lower_bound

/-- Flagship spatial bound `N(3, 3, 1) ≥ 14`. -/
public theorem spatial_triple_unit_tolerance_lower_bound :
    Claim.spatial_triple_unit_tolerance_lower_bound :=
  TruthMines.TolerantTverberg.spatial_triple_unit_tolerance_lower_bound

/-- Flagship planar 4-part bound `N(2, 4, 1) ≥ 16`. -/
public theorem planar_quadruple_unit_tolerance_lower_bound :
    Claim.planar_quadruple_unit_tolerance_lower_bound :=
  TruthMines.TolerantTverberg.planar_quadruple_unit_tolerance_lower_bound

/-- Flagship planar double-tolerance bound `N(2, 3, 2) ≥ 15`. -/
public theorem planar_triple_double_tolerance_lower_bound :
    Claim.planar_triple_double_tolerance_lower_bound :=
  TruthMines.TolerantTverberg.planar_triple_double_tolerance_lower_bound

/-- Strict improvement over Soberón's lower bound. -/
public theorem universal_bound_strictly_improves_soberon :
    Claim.universal_bound_strictly_improves_soberon :=
  TruthMines.TolerantTverberg.universal_bound_strictly_improves_soberon

/-- Strict improvement over Bereg–Haghpanah's planar lower bound. -/
public theorem planar_bound_strictly_improves_bereg_haghpanah :
    Claim.planar_bound_strictly_improves_bereg_haghpanah :=
  TruthMines.TolerantTverberg.planar_bound_strictly_improves_bereg_haghpanah

/-- Strict improvement over lifted Mulzer–Stein bounds. -/
public theorem universal_bound_strictly_improves_mulzer_stein_lifted :
    Claim.universal_bound_strictly_improves_mulzer_stein_lifted :=
  TruthMines.TolerantTverberg.universal_bound_strictly_improves_mulzer_stein_lifted

end TruthMines.Results.TolerantTverberg
