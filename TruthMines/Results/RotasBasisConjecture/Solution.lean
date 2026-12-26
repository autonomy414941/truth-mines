module

public import TruthMines.Results.RotasBasisConjecture.Statement
import TruthMines.Results.RotasBasisConjecture.CommonFlagPavingGluing

/-!
# Solution: Circulant Band, Common-Flag, and Paving Matroid Rota Basis Theorems
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.RotasBasisConjecture

theorem allLengthCirculantRank3RotaDecomposition :
    Claim.allLengthCirculantRank3RotaDecomposition :=
  fun M n => circulant_rank3_rectangular_rota M n

theorem offlineCommonFlagRankIncrementLe3Rota :
    Claim.offlineCommonFlagRankIncrementLe3Rota :=
  fun M {_ _ _} D hr {_} hF0 hF_mono B hB0 hB0_sub hAdapt =>
    common_flag_rank_increment_le3_rotas_basis M D hr hF0 hF_mono B hB0 hB0_sub hAdapt

theorem allLengthMultiPavingCirculantBandRota :
    Claim.allLengthMultiPavingCirculantBandRota :=
  fun {_} hr n A M hA hP hGround hDisj =>
    multi_paving_circulant_band_rota hr n A M hA hP hGround hDisj

theorem offlineCommonFlagPavingOrLe3Rota :
    Claim.offlineCommonFlagPavingOrLe3Rota :=
  fun M {_ _ _} D hr {_} hF0 hF_mono B hB0 hB0_sub hAdapt hStep =>
    common_flag_paving_or_le3_rotas_basis M D hr hF0 hF_mono B hB0 hB0_sub hAdapt hStep

end TruthMines.Results.RotasBasisConjecture
