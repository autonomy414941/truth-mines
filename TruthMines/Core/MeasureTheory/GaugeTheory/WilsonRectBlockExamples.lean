module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockChessboard

namespace TruthMines.Core.MeasureTheory.GaugeTheory

/-! Regression checks for reflected link anchors and shared faces. -/
open scoped BigOperators

private def fourSites (_ : Fin 4) : ℕ := 4
private def twoSites (_ : Fin 4) : ℕ := 2
private def onePair (_ : Fin 4) : ℕ := 1

private def oddTemporalBlock : WilsonBlockIndex onePair := Function.update 0 0 1

example {N : ℕ} (U : GaugeConfig N fourSites) :
    wilsonBlockMoveOn (L := fourSites) (M := onePair) (k := twoSites)
      (by intro; rfl) {0} oddTemporalBlock U (0, 0) =
    (U (Function.update (0 : Site4D fourSites) 0 3, 0))⁻¹ := by
  have hlink : placedWilsonLink (L := fourSites) (M := onePair) (k := twoSites)
      (by intro; rfl) {0} oddTemporalBlock (0, 0) =
      (Function.update (0 : Site4D fourSites) 0 3, 0) := by decide
  have hodd : (oddTemporalBlock 0).val % 2 ≠ 0 := by decide
  simp only [wilsonBlockMoveOn, Finset.mem_singleton, eq_self, true_and, hlink]
  exact ite_eq_left hodd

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
