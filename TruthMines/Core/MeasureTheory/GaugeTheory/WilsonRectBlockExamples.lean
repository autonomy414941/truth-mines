module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockChessboard

namespace TruthMines.Core.MeasureTheory.GaugeTheory

/-! Regression checks for reflected link anchors and shared faces. -/
open scoped BigOperators

private def fourSites (_ : Fin 4) : ℕ := 4
private def twoSites (_ : Fin 4) : ℕ := 2
private def onePair (_ : Fin 4) : ℕ := 1

private def oddTemporalBlock : WilsonBlockIndex onePair := Function.update 0 0 1

example : placedWilsonLink (L := fourSites) (M := onePair) (k := twoSites)
      (by intro; rfl) {0} oddTemporalBlock (0, 0) =
    (Function.update (0 : Site4D fourSites) 0 3, 0) := by
  decide

example : placedWilsonLink (L := fourSites) (M := onePair) (k := twoSites)
      (by intro; rfl) {0} oddTemporalBlock (Function.update (0 : Site4D fourSites) 0 2, 1) =
    (Function.update (0 : Site4D fourSites) 0 2, 1) := by
  decide

example : IsWilsonClosedBlockLink (L := fourSites) twoSites (Function.update (0 : Site4D fourSites) 0 2, 1) := by
  unfold IsWilsonClosedBlockLink
  decide

example : ¬ IsWilsonClosedBlockLink (L := fourSites) twoSites (Function.update (0 : Site4D fourSites) 0 2, 0) := by
  unfold IsWilsonClosedBlockLink
  decide

end TruthMines.Core.MeasureTheory.GaugeTheory
