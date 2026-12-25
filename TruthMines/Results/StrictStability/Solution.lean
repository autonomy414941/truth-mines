module

public import TruthMines.Results.StrictStability.Statement
import TruthMines.Results.StrictStability.Undecidable

/-!
# Solution: Undecidability of Strict Stability of Rational Matrix Families
-/

namespace TruthMines.Results.StrictStability

public theorem halting_reduction : Claim.halting_reduction :=
  halting_reduction_aux

public theorem boundary_not_re : Claim.boundary_not_re :=
  boundary_not_re_aux

public theorem joint_spectral_radius_undecidable : Claim.joint_spectral_radius_undecidable :=
  joint_spectral_radius_undecidable_aux

public theorem strict_stability_undecidable : Claim.strict_stability_undecidable :=
  strict_stability_undecidable_aux

end TruthMines.Results.StrictStability
