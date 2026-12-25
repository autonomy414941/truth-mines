module

public import TruthMines.Results.NestedSymmetricModularCircuits.Statement
import TruthMines.Results.NestedSymmetricModularCircuits.Main

/-!
# Solution: Depth-2 vs. Depth-`2h` Separations for Nested Block-Symmetric Modular Circuits
-/

namespace TruthMines.Results.NestedSymmetricModularCircuits

public theorem nested_symmetric_mod_size_depth_tradeoff :
    Claim.nested_symmetric_mod_size_depth_tradeoff :=
  fun {_} hr {_} hh {_} hk => nested_symmetric_mod_size_depth_tradeoff_aux hr hh hk

public theorem nested_symmetric_mod_superpolynomial_depth_separation :
    Claim.nested_symmetric_mod_superpolynomial_depth_separation :=
  fun {_} hr {_} hh E => nested_symmetric_mod_superpolynomial_depth_separation_aux hr hh E

end TruthMines.Results.NestedSymmetricModularCircuits
