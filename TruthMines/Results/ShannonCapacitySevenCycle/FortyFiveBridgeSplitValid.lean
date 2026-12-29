module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData
import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideValid
import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitSymmBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileBatchBeta
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileBatchGamma

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem fortyFiveBridgeSplit_tileBatch_Alpha_ok :
    ∀ rect ∈ fortyFiveBridgeSplitTileRects_Alpha, TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect := by
  have hEq : ((([(0, 8, 0, 8), (0, 16, 8, 8), (0, 24, 16, 8), (0, 28, 24, 4)] ++ [(0, 29, 28, 1), (0, 30, 29, 1), (0, 31, 30, 1), (0, 31, 31, 1)]) ++ ([(31, 1, 31, 1), (0, 31, 32, 1), (31, 2, 32, 1), (0, 34, 33, 1)] ++ [(0, 32, 34, 1), (32, 3, 34, 1), (0, 36, 35, 1), (0, 37, 36, 1)])) ++ (([(0, 38, 37, 1), (0, 31, 38, 1), (31, 7, 38, 1), (38, 1, 38, 1)] ++ [(0, 33, 39, 1), (33, 7, 39, 1), (0, 41, 40, 1), (0, 42, 41, 1)]) ++ ([(0, 33, 42, 1), (33, 9, 42, 1), (42, 1, 42, 1), (0, 44, 43, 1)] ++ [(0, 45, 44, 1), (0, 46, 45, 1)]))) = fortyFiveBridgeSplitTileRects_Alpha := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 8, 0, 8), (0, 16, 8, 8), (0, 24, 16, 8), (0, 28, 24, 4)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 29, 28, 1), (0, 30, 29, 1), (0, 31, 30, 1), (0, 31, 31, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(31, 1, 31, 1), (0, 31, 32, 1), (31, 2, 32, 1), (0, 34, 33, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 32, 34, 1), (32, 3, 34, 1), (0, 36, 35, 1), (0, 37, 36, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Delta_ok))) (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 38, 37, 1), (0, 31, 38, 1), (31, 7, 38, 1), (38, 1, 38, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Epsilon_ok) (tileRectOK_of_compactBatch (rects := [(0, 33, 39, 1), (33, 7, 39, 1), (0, 41, 40, 1), (0, 42, 41, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Zeta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 33, 42, 1), (33, 9, 42, 1), (42, 1, 42, 1), (0, 44, 43, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Eta_ok) (tileRectOK_of_compactBatch (rects := [(0, 45, 44, 1), (0, 46, 45, 1)]) rfl fortyFiveBridgeSplit_tileSub_Alpha_Theta_ok))))

private theorem fortyFiveBridgeSplit_tileBatch_Beta_ok :
    ∀ rect ∈ fortyFiveBridgeSplitTileRects_Beta, TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect := by
  have hEq : ((([(0, 47, 46, 1), (0, 48, 47, 1), (0, 49, 48, 1), (0, 50, 49, 1)] ++ [(0, 45, 50, 2), (45, 7, 50, 2), (0, 46, 52, 2), (46, 8, 52, 2)]) ++ ([(0, 46, 54, 2), (46, 10, 54, 2), (0, 54, 56, 1), (54, 3, 56, 1)] ++ [(0, 48, 57, 1), (48, 10, 57, 1), (0, 48, 58, 1), (48, 11, 58, 1)])) ++ (([(0, 46, 59, 1), (46, 14, 59, 1), (0, 59, 60, 1), (59, 2, 60, 1)] ++ [(0, 60, 61, 1), (60, 2, 61, 1), (0, 60, 62, 1), (60, 3, 62, 1)]) ++ ([(0, 61, 63, 1), (61, 3, 63, 1), (0, 56, 64, 1), (56, 9, 64, 1)] ++ [(0, 53, 65, 1), (53, 13, 65, 1)]))) = fortyFiveBridgeSplitTileRects_Beta := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 47, 46, 1), (0, 48, 47, 1), (0, 49, 48, 1), (0, 50, 49, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 45, 50, 2), (45, 7, 50, 2), (0, 46, 52, 2), (46, 8, 52, 2)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 46, 54, 2), (46, 10, 54, 2), (0, 54, 56, 1), (54, 3, 56, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 48, 57, 1), (48, 10, 57, 1), (0, 48, 58, 1), (48, 11, 58, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Delta_ok))) (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 46, 59, 1), (46, 14, 59, 1), (0, 59, 60, 1), (59, 2, 60, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Epsilon_ok) (tileRectOK_of_compactBatch (rects := [(0, 60, 61, 1), (60, 2, 61, 1), (0, 60, 62, 1), (60, 3, 62, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Zeta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 61, 63, 1), (61, 3, 63, 1), (0, 56, 64, 1), (56, 9, 64, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Eta_ok) (tileRectOK_of_compactBatch (rects := [(0, 53, 65, 1), (53, 13, 65, 1)]) rfl fortyFiveBridgeSplit_tileSub_Beta_Theta_ok))))

private theorem fortyFiveBridgeSplit_tileBatch_Gamma_ok :
    ∀ rect ∈ fortyFiveBridgeSplitTileRects_Gamma, TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect := by
  have hEq : ([(0, 53, 66, 1), (53, 14, 66, 1), (0, 49, 67, 1), (49, 19, 67, 1)] ++ ([(0, 56, 68, 1), (56, 13, 68, 1), (0, 57, 69, 1), (57, 13, 69, 1)] ++ [(0, 45, 70, 2), (45, 19, 70, 2), (64, 8, 70, 2), (0, 76, 72, 4)])) = fortyFiveBridgeSplitTileRects_Gamma := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 53, 66, 1), (53, 14, 66, 1), (0, 49, 67, 1), (49, 19, 67, 1)]) rfl fortyFiveBridgeSplit_tileSub_Gamma_Alpha_ok) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 56, 68, 1), (56, 13, 68, 1), (0, 57, 69, 1), (57, 13, 69, 1)]) rfl fortyFiveBridgeSplit_tileSub_Gamma_Beta_ok) (tileRectOK_of_compactBatch (rects := [(0, 45, 70, 2), (45, 19, 70, 2), (64, 8, 70, 2), (0, 76, 72, 4)]) rfl fortyFiveBridgeSplit_tileSub_Gamma_Gamma_ok)))

theorem fortyFiveBridgeSplit_valid : ValidShape 45 76 fortyFiveBridgeSplitSizes fortyFiveBridgeSplitSepByA :=
  validShape_of_localShardedProduct (by decide) quadragesimalWide_valid quinticPower_valid
    fortyFiveBridgeSplit_sz_cov_ok fortyFiveBridgeSplit_sz_batch_ok
    fortyFiveBridgeSplit_symm_cov_ok (checkBwSymmBlockBatch_sound fortyFiveBridgeSplit_symm_Alpha_ok)
    fortyFiveBridgeSplit_cov_ok (fun _ => (tileRectOK_append fortyFiveBridgeSplit_tileBatch_Alpha_ok (tileRectOK_append fortyFiveBridgeSplit_tileBatch_Beta_ok fortyFiveBridgeSplit_tileBatch_Gamma_ok)))

end TruthMines.ShannonCapacitySevenCycle
