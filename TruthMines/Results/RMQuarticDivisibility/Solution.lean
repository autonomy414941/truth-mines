module

public import TruthMines.Results.RMQuarticDivisibility.Statement
import TruthMines.Results.RMQuarticDivisibility.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.RMQuarticDivisibility

public theorem saller_conjecture_6_10 : Claim.saller_conjecture_6_10 :=
  fun {_ _ _} L c hc => saller_conjecture_6_10_aux L c hc

public theorem isTwistedCMSecantClass_iff_untwisted_mul_sq :
    Claim.isTwistedCMSecantClass_iff_untwisted_mul_sq :=
  fun {_ _ _} L {_} hf h q c => isTwistedCMSecantClass_iff_untwisted_mul_sq_aux L hf h q c

public theorem saller_theorem_6_7_all_lattices : Claim.saller_theorem_6_7_all_lattices :=
  fun {_ _ _} L hϖ f h hf q hq c hsec hc =>
    saller_theorem_6_7_all_lattices_aux L hϖ f h hf q hq c hsec hc

public theorem saller_theorem_6_13_all_lattices : Claim.saller_theorem_6_13_all_lattices :=
  fun {_ _ _} L hϖ f h q hf hq1 hq2 hnsq c hne hsec hc =>
    saller_theorem_6_13_all_lattices_aux L hϖ f h q hf hq1 hq2 hnsq c hne hsec hc

end TruthMines.Results.RMQuarticDivisibility
