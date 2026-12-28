module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryData
import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryMetaCert
import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondarySymmBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondarySymmBatchBeta
import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryTileBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryTileBatchBeta

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem decicSecondary_tileBatch_Alpha_ok :
    ∀ rect ∈ decicSecondaryTileRects_Alpha, TileRectOK quinticPowerSepByA quinticPowerSepByA decicSecondaryRowsPacked decicSecondarySepByA 1309 rect := by
  have hEq : ((([(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32)] ++ [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)]) ++ ([(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)] ++ [(0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32)])) ++ (([(0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32)] ++ [(0, 672, 640, 32), (0, 704, 672, 32), (0, 736, 704, 32), (0, 768, 736, 32)]) ++ ([(0, 800, 768, 32), (0, 832, 800, 32), (0, 864, 832, 32), (0, 896, 864, 32)] ++ [(0, 928, 896, 32), (0, 960, 928, 32)]))) = decicSecondaryTileRects_Alpha := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32)]) rfl decicSecondary_tileSub_Alpha_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)]) rfl decicSecondary_tileSub_Alpha_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)]) rfl decicSecondary_tileSub_Alpha_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32)]) rfl decicSecondary_tileSub_Alpha_Delta_ok))) (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32)]) rfl decicSecondary_tileSub_Alpha_Epsilon_ok) (tileRectOK_of_compactBatch (rects := [(0, 672, 640, 32), (0, 704, 672, 32), (0, 736, 704, 32), (0, 768, 736, 32)]) rfl decicSecondary_tileSub_Alpha_Zeta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 800, 768, 32), (0, 832, 800, 32), (0, 864, 832, 32), (0, 896, 864, 32)]) rfl decicSecondary_tileSub_Alpha_Eta_ok) (tileRectOK_of_compactBatch (rects := [(0, 928, 896, 32), (0, 960, 928, 32)]) rfl decicSecondary_tileSub_Alpha_Theta_ok))))

private theorem decicSecondary_tileBatch_Beta_ok :
    ∀ rect ∈ decicSecondaryTileRects_Beta, TileRectOK quinticPowerSepByA quinticPowerSepByA decicSecondaryRowsPacked decicSecondarySepByA 1309 rect := by
  have hEq : ([(0, 992, 960, 32), (0, 1024, 992, 32), (0, 1056, 1024, 32), (0, 1088, 1056, 32)] ++ ([(0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32), (0, 1216, 1184, 32)] ++ [(0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1309, 1280, 29)])) = decicSecondaryTileRects_Beta := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 992, 960, 32), (0, 1024, 992, 32), (0, 1056, 1024, 32), (0, 1088, 1056, 32)]) rfl decicSecondary_tileSub_Beta_Alpha_ok) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32), (0, 1216, 1184, 32)]) rfl decicSecondary_tileSub_Beta_Beta_ok) (tileRectOK_of_compactBatch (rects := [(0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1309, 1280, 29)]) rfl decicSecondary_tileSub_Beta_Gamma_ok)))

theorem decicSecondary_valid : ValidShape 10 1309 decicSecondarySizes decicSecondarySepByA :=
  validShape_of_localShardedProduct (by decide) quinticPower_valid quinticPower_valid
    decicSecondary_sz_cov_ok decicSecondary_sz_batch_ok
    decicSecondary_symm_cov_ok (fastSymmOK_append (checkBwSymmBlockBatch_sound decicSecondary_symm_Alpha_ok) (checkBwSymmBlockBatch_sound decicSecondary_symm_Beta_ok))
    decicSecondary_cov_ok (fun _ => (tileRectOK_append decicSecondary_tileBatch_Alpha_ok decicSecondary_tileBatch_Beta_ok))

end TruthMines.ShannonCapacitySevenCycle
