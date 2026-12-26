module

public import TruthMines.Results.StanleyOscillation.Statement
import TruthMines.Results.StanleyOscillation.Odd
import TruthMines.Results.StanleyOscillation.Even

/-!
# Nonconvergence of Stanley depth for quotients by ordinary powers

One fixed proper nonzero monomial ideal on nine variables has
quotient Stanley depth at least two exactly at the odd positive powers.
-/

namespace TruthMines.Results.StanleyOscillation

open Core.Combinatorics

/-- The threshold at two alternates at every positive integer. Finite
decompositions exist at all indices, including the even ones. -/
public theorem quotient_oscillation : Claim.quotient_oscillation := by
  obtain ⟨hne,h₀,hu⟩ := example_ideal
  refine ⟨ideal,hne,h₀,hu,fun k hk => ⟨all_finite k,?_,odd_lower⟩⟩
  rintro ⟨P,hp,hd⟩
  by_contra hn
  obtain ⟨s,hs,hl⟩ := even_upper (by omega) hk P hp
  exact hl.not_ge (hd s hs)

end TruthMines.Results.StanleyOscillation
