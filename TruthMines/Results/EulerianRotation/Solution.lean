module

public import TruthMines.Results.EulerianRotation.Statement
import TruthMines.Results.EulerianRotation.Threshold

/-!
# Solutions for Binary Eulerian Synchronization at Every Even Order
-/

namespace TruthMines.Results.EulerianRotation

public theorem rotation_threshold : Claim.rotation_threshold :=
  fun h => rotation_threshold_proof h

public theorem even_eulerian_threshold : Claim.even_eulerian_threshold :=
  fun n _ hn he => even_eulerian_threshold_proof n hn he

end TruthMines.Results.EulerianRotation
