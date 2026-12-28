module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideData
import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileSoundness
import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideSymmBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideTileBatchAlpha
import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideTileBatchBeta

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem quadragesimalWide_tileBatch_Alpha_ok :
    ∀ rect ∈ quadragesimalWideTileRects_Alpha, TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect := by
  have hEq : ((([(0, 16, 0, 16), (0, 19, 16, 16), (19, 13, 16, 16), (0, 36, 32, 4)] ++ [(0, 38, 36, 2), (0, 40, 38, 2), (0, 44, 40, 4), (0, 46, 44, 2)]) ++ ([(0, 48, 46, 2), (0, 64, 48, 16), (0, 96, 64, 32), (0, 128, 96, 32)] ++ [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)])) ++ (([(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)] ++ [(0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32)]) ++ ([(0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32)] ++ [(0, 672, 640, 32), (0, 704, 672, 32)]))) = quadragesimalWideTileRects_Alpha := rfl
  exact hEq ▸ (tileRectOK_append (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 16, 0, 16), (0, 19, 16, 16), (19, 13, 16, 16), (0, 36, 32, 4)]) rfl quadragesimalWide_tileSub_Alpha_Alpha_ok) (tileRectOK_of_compactBatch (rects := [(0, 38, 36, 2), (0, 40, 38, 2), (0, 44, 40, 4), (0, 46, 44, 2)]) rfl quadragesimalWide_tileSub_Alpha_Beta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 48, 46, 2), (0, 64, 48, 16), (0, 96, 64, 32), (0, 128, 96, 32)]) rfl quadragesimalWide_tileSub_Alpha_Gamma_ok) (tileRectOK_of_compactBatch (rects := [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32)]) rfl quadragesimalWide_tileSub_Alpha_Delta_ok))) (tileRectOK_append (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32)]) rfl quadragesimalWide_tileSub_Alpha_Epsilon_ok) (tileRectOK_of_compactBatch (rects := [(0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32)]) rfl quadragesimalWide_tileSub_Alpha_Zeta_ok)) (tileRectOK_append (tileRectOK_of_compactBatch (rects := [(0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32)]) rfl quadragesimalWide_tileSub_Alpha_Eta_ok) (tileRectOK_of_compactBatch (rects := [(0, 672, 640, 32), (0, 704, 672, 32)]) rfl quadragesimalWide_tileSub_Alpha_Theta_ok))))

private theorem quadragesimalWide_tileBatch_Beta_ok :
    ∀ rect ∈ quadragesimalWideTileRects_Beta, TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect := by
  have hEq : [(0, 736, 704, 32), (0, 768, 736, 32), (0, 800, 768, 32), (0, 818, 800, 18)] = quadragesimalWideTileRects_Beta := rfl
  exact hEq ▸ (tileRectOK_of_compactBatch (rects := [(0, 736, 704, 32), (0, 768, 736, 32), (0, 800, 768, 32), (0, 818, 800, 18)]) rfl quadragesimalWide_tileSub_Beta_Alpha_ok)

theorem quadragesimalWide_valid : ValidShape 40 818 quadragesimalWideSizes quadragesimalWideSepByA :=
  validShape_of_localShardedProduct (by decide) midThirtyFiveTower_valid quinticPower_valid
    quadragesimalWide_sz_cov_ok quadragesimalWide_sz_batch_ok
    quadragesimalWide_symm_cov_ok (checkBwSymmBlockBatch_sound quadragesimalWide_symm_Alpha_ok)
    quadragesimalWide_cov_ok (fun _ => (tileRectOK_append quadragesimalWide_tileBatch_Alpha_ok quadragesimalWide_tileBatch_Beta_ok))

end TruthMines.ShannonCapacitySevenCycle
