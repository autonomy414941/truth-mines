module

public import TruthMines.Results.EulerianBinary.Statement
import TruthMines.Results.EulerianBinary.Threshold

/-!
# Solution for the Binary Eulerian Lower Bound at Every Odd Order
-/

namespace TruthMines.Results.EulerianBinary

public theorem binary_eulerian_threshold : Claim.binary_eulerian_threshold :=
  fun n _ hn ho => binary_eulerian_threshold_proof n hn ho

end TruthMines.Results.EulerianBinary
