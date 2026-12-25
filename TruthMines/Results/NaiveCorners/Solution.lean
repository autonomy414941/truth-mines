module

public import TruthMines.Results.NaiveCorners.Statement
import TruthMines.Results.NaiveCorners.Syndetic

/-!
# Solutions for Popular Differences for Naive Corners in Finite Groups
-/

namespace TruthMines.Results.NaiveCorners

/-- Explicit parameters. The covering set has size at most `n³` as soon as the
quasirandomness is at least `n ≥ 5 (2/ε)⁸`. -/
public theorem syndetic_bound.{u} : Claim.syndetic_bound.{u} :=
  syndetic_bound_aux.{u}

/-- The good steps of Austin's Theorem B are uniformly left-syndetic.
For every `g`, one of the tested steps `h * g` is good, so the left translates
of the good set by the inverses of members of `H` cover the group. -/
public theorem popular_naive_corners_syndetic.{u} : Claim.popular_naive_corners_syndetic.{u} :=
  popular_naive_corners_syndetic_aux.{u}

end TruthMines.Results.NaiveCorners
