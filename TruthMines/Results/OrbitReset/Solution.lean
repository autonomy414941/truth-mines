module

public import TruthMines.Results.OrbitReset.Statement
import TruthMines.Results.OrbitReset.Reset

/-!
# Solution for Subcubic Synchronization with Boundedly Many Permutation Orbits
-/

namespace TruthMines.Results.OrbitReset

public theorem orbit_subcubic.{u, v} : Claim.orbit_subcubic.{u, v} :=
  fun r d m hm => orbit_subcubic_proof.{u, v} r d m hm

end TruthMines.Results.OrbitReset
