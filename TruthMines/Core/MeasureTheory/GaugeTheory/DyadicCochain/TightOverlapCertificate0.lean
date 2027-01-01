/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FrameOverlap
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightData

/-! # Exact compact-frame correlation coefficients (tight witness) -/
@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem tightPackedOverlapAbs_0_0 :
    sumAbsNumerator (packedOverlapNumerators (faceTerms tightData) 0 0)=11358350408 := by
  decide +kernel

theorem tightOverlapAbs_0_0 :
    sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408 := by
  rw [overlapNumerators,sumAbs_unpackTerms,tightPackedOverlapAbs_0_0]

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
