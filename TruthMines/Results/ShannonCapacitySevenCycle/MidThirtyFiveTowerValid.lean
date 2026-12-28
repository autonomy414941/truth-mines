module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryValid
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerSymmBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileBatchBeta

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem midThirtyFiveTower_tileBatch_Alpha_ok :
    ∀ rect ∈ midThirtyFiveTowerTileRects_Alpha, TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect := by
  have hEq : ((([(0, 32, 0, 32), (0, 46, 32, 32), (46, 18, 32, 32), (0, 96, 64, 32)] ++ [(0, 112, 96, 16), (0, 128, 112, 16), (0, 144, 128, 16), (0, 157, 144, 16)]) ++ ([(157, 3, 144, 16), (0, 141, 160, 32), (141, 28, 160, 32), (169, 23, 160, 32)] ++ [(0, 200, 192, 8), (0, 208, 200, 8), (0, 207, 208, 16), (207, 17, 208, 16)])) ++ (([(0, 214, 224, 32), (214, 42, 224, 32), (0, 264, 256, 8), (0, 272, 264, 8)] ++ [(0, 245, 272, 16), (245, 43, 272, 16), (0, 193, 288, 32), (193, 77, 288, 32)]) ++ ([(270, 50, 288, 32), (0, 205, 320, 32), (205, 71, 320, 32), (276, 76, 320, 32)] ++ [(0, 286, 352, 32), (286, 98, 352, 32)]))) = midThirtyFiveTowerTileRects_Alpha := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 32, 0, 32), (0, 46, 32, 32), (46, 18, 32, 32), (0, 96, 64, 32)]) rfl midThirtyFiveTower_tileSub_Alpha_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 112, 96, 16), (0, 128, 112, 16), (0, 144, 128, 16), (0, 157, 144, 16)]) rfl midThirtyFiveTower_tileSub_Alpha_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(157, 3, 144, 16), (0, 141, 160, 32), (141, 28, 160, 32), (169, 23, 160, 32)]) rfl midThirtyFiveTower_tileSub_Alpha_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 200, 192, 8), (0, 208, 200, 8), (0, 207, 208, 16), (207, 17, 208, 16)]) rfl midThirtyFiveTower_tileSub_Alpha_Delta_ok))) (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 214, 224, 32), (214, 42, 224, 32), (0, 264, 256, 8), (0, 272, 264, 8)]) rfl midThirtyFiveTower_tileSub_Alpha_Epsilon_ok) (tileRectOK_of_compactBatch (rects := [(0, 245, 272, 16), (245, 43, 272, 16), (0, 193, 288, 32), (193, 77, 288, 32)]) rfl midThirtyFiveTower_tileSub_Alpha_Zeta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(270, 50, 288, 32), (0, 205, 320, 32), (205, 71, 320, 32), (276, 76, 320, 32)]) rfl midThirtyFiveTower_tileSub_Alpha_Eta_ok) (tileRectOK_of_compactBatch (rects := [(0, 286, 352, 32), (286, 98, 352, 32)]) rfl midThirtyFiveTower_tileSub_Alpha_Theta_ok))))

private theorem midThirtyFiveTower_tileBatch_Beta_ok :
    ∀ rect ∈ midThirtyFiveTowerTileRects_Beta, TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect := by
  have hEq : [(0, 386, 384, 2)] = midThirtyFiveTowerTileRects_Beta := rfl
  exact hEq ▸ (tileRectOK_of_compactBatch (rects := [(0, 386, 384, 2)]) rfl midThirtyFiveTower_tileSub_Beta_Alpha_ok)

theorem midThirtyFiveTower_valid : ValidShape 35 386 midThirtyFiveTowerSizes midThirtyFiveTowerSepByA :=
  validShape_of_localShardedProduct (by decide) trigesimalPrimary_valid quinticPower_valid
    midThirtyFiveTower_sz_cov_ok midThirtyFiveTower_sz_batch_ok
    midThirtyFiveTower_symm_cov_ok (checkBwSymmBlockBatch_sound midThirtyFiveTower_symm_Alpha_ok)
    midThirtyFiveTower_cov_ok (fun _ => (tileRectOK_append midThirtyFiveTower_tileBatch_Alpha_ok midThirtyFiveTower_tileBatch_Beta_ok))

end TruthMines.ShannonCapacitySevenCycle
