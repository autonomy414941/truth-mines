module

public import TruthMines.Results.GallaiPathDecomposition.Statement
import TruthMines.Results.GallaiPathDecomposition.Main

/-!
# Solution for Gallai's Path Decomposition Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.GallaiPathDecomposition

public theorem gallaiDeanKouiderPathBound.{u} :
    Claim.gallaiDeanKouiderPathBound.{u} := by
  intro _ _ _ G _
  exact gallai_dean_kouider_path_bound G

public theorem gallaiRegularPathBound.{u} :
    Claim.gallaiRegularPathBound.{u} := by
  intro _ _ _ G _ _ hGe hReg
  exact gallai_regular_path_bound G hGe hReg

public theorem gallaiRegularPathBoundRat.{u} :
    Claim.gallaiRegularPathBoundRat.{u} := by
  intro _ _ _ G _ _ hGe hReg
  exact gallai_regular_path_bound_rat G hGe hReg

public theorem gallaiConnectedRegularPathBound.{u} :
    Claim.gallaiConnectedRegularPathBound.{u} := by
  intro _ _ _ G _ _ hConn hCard hReg
  exact gallai_connected_regular_path_bound G hConn hCard hReg

public theorem gallaiSixRegularPathBound.{u} :
    Claim.gallaiSixRegularPathBound.{u} := by
  intro _ _ _ G _ hReg
  exact gallai_six_regular_path_bound G hReg

public theorem gallaiEightRegularPathBound.{u} :
    Claim.gallaiEightRegularPathBound.{u} := by
  intro _ _ _ G _ hReg
  exact gallai_eight_regular_path_bound G hReg

public theorem gallaiConnectedBoundedRatioPathBound.{u} :
    Claim.gallaiConnectedBoundedRatioPathBound.{u} := by
  intro _ _ _ G _ _ hRatio hConn hCard hDegRatio
  exact gallai_connected_bounded_ratio_path_bound G hRatio hConn hCard hDegRatio

public theorem gallaiConnectedBoundedMaxDegreePathBound.{u} :
    Claim.gallaiConnectedBoundedMaxDegreePathBound.{u} := by
  intro _ _ _ G _ _ hBoundPos hConn hCard hMaxDeg
  exact gallai_connected_bounded_maxDegree_path_bound G hBoundPos hConn hCard hMaxDeg

end TruthMines.Results.GallaiPathDecomposition
