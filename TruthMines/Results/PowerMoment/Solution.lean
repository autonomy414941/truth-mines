module

public import TruthMines.Results.PowerMoment.Statement
import TruthMines.Results.PowerMoment.Moment
import TruthMines.Results.PowerMoment.Diagonal
import TruthMines.Results.PowerMoment.ThreePowers

/-!
# Proofs for the Sixth Moment of Weyl Sums
-/

namespace TruthMines.Results.PowerMoment

public theorem energy_bound : Claim.energy_bound :=
  fun {_} hℓ {_} hε => _root_.PowerMoment.energy_bound hℓ hε

/-- The number of ordered positive solutions of
`x₁^ℓ+x₂^ℓ+x₃^ℓ = y₁^ℓ+y₂^ℓ+y₃^ℓ` in the box of side `B` is `O_{ℓ,ε}(B^(3+ε))`. -/
public theorem sixth_moment : Claim.sixth_moment :=
  fun {_} hℓ {_} hε => _root_.PowerMoment.sixth_moment hℓ hε

/-- All six coefficients are arbitrary nonzero integers. The constant is
independent of them and of the right-hand side. Zero and negative inputs
and all of the linear spaces on the hypersurface are included. -/
public theorem diagonal : Claim.diagonal :=
  fun {_} hℓ {_} hε => _root_.PowerMoment.diagonal hℓ hε

/-- At least `c N^(3/ℓ-ε)` distinct integers in `[1,N]` are sums of three positive powers. -/
public theorem three_powers : Claim.three_powers :=
  fun {_} hℓ {_} hε => _root_.PowerMoment.three_powers hℓ hε

end TruthMines.Results.PowerMoment
