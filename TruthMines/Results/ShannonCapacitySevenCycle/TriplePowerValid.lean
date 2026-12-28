module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerData
import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerMetaCert
import TruthMines.Results.ShannonCapacitySevenCycle.PairPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterValid
import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerSymmBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerTileBatchAlpha

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem triplePower_tileBatch_Alpha_ok :
    ∀ rect ∈ triplePowerTileRects_Alpha, TileRectOK pairPowerSepByA unitLetterSepByA triplePowerRowsPacked triplePowerSepByA 479 rect := by
  have hEq : (([(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32)] ++ [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)]) ++ ([(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)] ++ [(0, 416, 384, 32), (0, 448, 416, 32), (0, 479, 448, 31)])) = triplePowerTileRects_Alpha := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32)]) rfl triplePower_tileSub_Alpha_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)]) rfl triplePower_tileSub_Alpha_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)]) rfl triplePower_tileSub_Alpha_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 416, 384, 32), (0, 448, 416, 32), (0, 479, 448, 31)]) rfl triplePower_tileSub_Alpha_Delta_ok)))

theorem triplePower_valid : ValidShape 3 479 triplePowerSizes triplePowerSepByA :=
  validShape_of_localShardedProduct (by decide) pairPower_valid unitLetter_valid
    triplePower_sz_cov_ok triplePower_sz_batch_ok
    triplePower_symm_cov_ok (checkBwSymmBlockBatch_sound triplePower_symm_Alpha_ok)
    triplePower_cov_ok (fun _ => triplePower_tileBatch_Alpha_ok)

end TruthMines.ShannonCapacitySevenCycle
