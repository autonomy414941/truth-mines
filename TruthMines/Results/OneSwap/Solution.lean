module

public import TruthMines.Results.OneSwap.Statement
import TruthMines.Results.OneSwap.Safety

/-!
# Solution for Four-Process 2-Set Agreement with One Swap Object
-/

namespace TruthMines.Results.OneSwap

public theorem counterexample : Claim.counterexample :=
  ⟨by decide, by decide, Local, algorithm, safe, three_steps⟩

end TruthMines.Results.OneSwap
