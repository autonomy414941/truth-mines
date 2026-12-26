module

public import TruthMines.Results.AxisymmetricHorizonBound.Statement
public import TruthMines.Results.AxisymmetricHorizonBound.Meridian

namespace TruthMines.Results.AxisymmetricHorizonBound

/-- The sharp area-angular momentum-charge bound, with no sign restriction on Λ. -/
public theorem area_angular_momentum_charge : Claim.area_angular_momentum_charge := by
  intro a Λ X P H E B hx hr hE hB hs
  obtain ⟨u,hu⟩ := hs
  refine minimize a Λ (E 1 ^ 2 + B 1 ^ 2) (momentum a X H E B) hx.1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro k
  exact (integrate_meridian hx hr hu k).trans_eq (jump hx hE hB P u k Λ)

end TruthMines.Results.AxisymmetricHorizonBound
