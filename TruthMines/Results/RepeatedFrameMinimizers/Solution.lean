module

public import TruthMines.Results.RepeatedFrameMinimizers.Statement
import TruthMines.Results.RepeatedFrameMinimizers.Main
import TruthMines.Results.RepeatedFrameMinimizers.UniformTransition

/-!
# Solution for Transition Exponents of Repeated Orthonormal Bases
-/

set_option autoImplicit false

namespace TruthMines.Results.RepeatedFrameMinimizers

public theorem repeatedFrameTransitionRateAndUniqueness :
    Claim.repeatedFrameTransitionRateAndUniqueness :=
  repeated_frame_minimizers_full

public theorem optimalitySet_eq_interval.{u} :
    Claim.optimalitySet_eq_interval.{u} :=
  fun 𝕜 _ _ _ _ hd hk hl hu => optimalitySet_eq_interval_aux 𝕜 hd hk hl hu

public theorem unique_below_transition.{u} :
    Claim.unique_below_transition.{u} :=
  fun {_} _ {_ _ _} hd hk hl hu {_} hp hpt {_} hX => unique_below_transition_aux hd hk hl hu hp hpt hX

public theorem transitionExponent_planar_lt.{u} :
    Claim.transitionExponent_planar_lt.{u} :=
  fun 𝕜 _ _ hk => transitionExponent_planar_lt_aux 𝕜 hk

public theorem uniform_transition_gap.{u} :
    Claim.uniform_transition_gap.{u} :=
  fun 𝕜 _ _ _ _ hk hr hrd => uniform_transition_gap_aux 𝕜 hk hr hrd

public theorem uniform_transition_limit.{u} :
    Claim.uniform_transition_limit.{u} :=
  fun {_} hε => uniform_transition_limit_aux hε

public theorem quotient_invariance_iff_asymptotic_midpoints.{u} :
    Claim.quotient_invariance_iff_asymptotic_midpoints.{u} :=
  fun 𝕜 _ _ hk => quotient_invariance_iff_asymptotic_midpoints_aux 𝕜 hk

public theorem repeated_basis_optimality_of_quotient.{u} :
    Claim.repeated_basis_optimality_of_quotient.{u} :=
  fun {_} _ {_ _ _} hd hk hl hu {_} hp0 hp {_} hX =>
    repeated_basis_optimality_of_quotient_aux hd hk hl hu hp0 hp hX

end TruthMines.Results.RepeatedFrameMinimizers
