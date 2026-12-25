module

public import TruthMines.Results.KissingNumberObstructions.Statement
import TruthMines.Results.KissingNumberObstructions.TypedPairCaps

/-!
# Proofs for Low-Dimensional Kissing Number Obstructions (`5 ≤ d ≤ 8`)

Proves all four headline claims in
`TruthMines.Results.KissingNumberObstructions.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Results.KissingNumberObstructions

public theorem dimension5NearAntipodalPairCap20_proved :
    Claim.dimension5NearAntipodalPairCap20_proved :=
  fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim5_le_20 hX hε0 hε1 x y hx hy hnear hdist

public theorem nearAntipodalPairCapsDimensions6Through8_proved :
    Claim.nearAntipodalPairCapsDimensions6Through8_proved :=
  ⟨fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim6_le_36 hX hε0 hε1 x y hx hy hnear hdist,
   fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim7_le_63 hX hε0 hε1 x y hx hy hnear hdist,
   fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim8_le_120 hX hε0 hε1 x y hx hy hnear hdist⟩

public theorem dimension6AboveRecordAntipodalPairCaps_proved :
    Claim.dimension6AboveRecordAntipodalPairCaps_proved :=
  ⟨fun _ hX hc => kissing_dim6_card_73_antipodalPart_le_56 hX hc,
   fun _ hX hc => kissing_dim6_card_74_antipodalPart_le_48 hX hc,
   fun _ hX hc => kissing_dim6_card_75_antipodalPart_le_42 hX hc,
   fun _ hX hc => kissing_dim6_card_76_antipodalPart_le_38 hX hc⟩

public theorem dimension7AboveRecordAntipodalPairCaps_proved :
    Claim.dimension7AboveRecordAntipodalPairCaps_proved :=
  ⟨fun _ hX hc => kissing_dim7_card_127_antipodalPart_le_110 hX hc,
   fun _ hX hc => kissing_dim7_card_128_antipodalPart_le_102 hX hc,
   fun _ hX hc => kissing_dim7_card_129_antipodalPart_le_96 hX hc,
   fun _ hX hc => kissing_dim7_card_130_antipodalPart_le_92 hX hc,
   fun _ hX hc => kissing_dim7_card_131_antipodalPart_le_88 hX hc,
   fun _ hX hc => kissing_dim7_card_132_antipodalPart_le_84 hX hc⟩

end TruthMines.Results.KissingNumberObstructions
