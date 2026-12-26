module

public import TruthMines.Results.SkewAndSymmetricHadamardOpenOrders.Statement
import TruthMines.Results.SkewAndSymmetricHadamardOpenOrders.SymmetricDesignObstruction
import TruthMines.Results.SkewAndSymmetricHadamardOpenOrders.YamadaKiyasuTransfer
import TruthMines.Results.SkewAndSymmetricHadamardOpenOrders.SymmetrySpectraObstructions

/-!
# Solutions for Skew-Hadamard, Symmetric Hadamard, and Symmetric Orthogonal Design Obstructions
-/

set_option autoImplicit false

namespace TruthMines.Results.SkewAndSymmetricHadamardOpenOrders

public theorem symmetric_one_one_design_order_le_four :
    Claim.symmetric_one_one_design_order_le_four :=
  fun hD => symmetric_one_one_design_order_le_four_proof hD

public theorem symmetric_one_one_design_exists_iff :
    Claim.symmetric_one_one_design_exists_iff :=
  fun hm => symmetric_one_one_design_exists_iff_proof hm

public theorem no_symmetric_one_one_design_of_one_lt :
    Claim.no_symmetric_one_one_design_of_one_lt :=
  fun hn => no_symmetric_one_one_design_of_one_lt_proof hn

public theorem noSymmetricOneOneDesignTheorem :
    Claim.noSymmetricOneOneDesignTheorem :=
  ⟨fun _ _ _ _ hD => symmetric_one_one_design_order_le_four_proof hD,
   fun _ hm => symmetric_one_one_design_exists_iff_proof hm,
   fun _ _ _ _ hn => no_symmetric_one_one_design_of_one_lt_proof hn⟩

public theorem yamadaKiyasu_symmetric_transfer :
    Claim.yamadaKiyasu_symmetric_transfer :=
  fun hMN hHw => yamadaKiyasu_symmetric_transfer_proof hMN hHw

public theorem even_cycle_count_of_comm_sq_zmod :
    Claim.even_cycle_count_of_comm_sq_zmod :=
  fun hp hodd A hsq hnr => even_cycle_count_of_comm_sq_zmod_proof hp hodd A hsq hnr

end TruthMines.Results.SkewAndSymmetricHadamardOpenOrders
