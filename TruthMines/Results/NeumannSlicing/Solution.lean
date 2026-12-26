module

public import TruthMines.Results.NeumannSlicing.Statement
import TruthMines.Results.NeumannSlicing.Counting
import TruthMines.Results.NeumannSlicing.Dimensions
import TruthMines.Results.NeumannSlicing.Uniform

/-!
# Solutions for Universal Neumann Counting Bounds by Slicing
-/

namespace TruthMines.Results.NeumannSlicing

public theorem neumann_slicing : Claim.neumann_slicing := by
  intro d k hd Ω hm hΩ Λ hΛ hk
  exact neumann_slicing_proof hd hm hΩ hΛ hk

public theorem slicingFraction_two : Claim.slicingFraction_two :=
  slicingFraction_two_proof

public theorem slicingFraction_three : Claim.slicingFraction_three :=
  slicingFraction_three_proof

public theorem kroger_lt_slicingFraction : Claim.kroger_lt_slicingFraction :=
  fun hd => kroger_lt_slicingFraction_proof hd

public theorem neumann_planar : Claim.neumann_planar := by
  intro k Ω hm hΩ Λ hΛ hk
  exact neumann_planar_proof hm hΩ hΛ hk

public theorem neumann_moment : Claim.neumann_moment := by
  intro d k hd Ω hm hΩ Λ hΛ hk
  exact neumann_moment_proof hd hm hΩ hΛ hk

public theorem uniform_le_momentFraction : Claim.uniform_le_momentFraction :=
  fun hd => uniform_le_momentFraction_proof hd

public theorem slicing_lt_moment : Claim.slicing_lt_moment :=
  fun hd => slicing_lt_moment_proof hd

public theorem neumann_uniform : Claim.neumann_uniform := by
  intro d k hd Ω hm hΩ Λ hΛ hk
  exact neumann_uniform_proof hd hm hΩ hΛ hk

end TruthMines.Results.NeumannSlicing
