/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricFrameBounds
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate00
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate01
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate02
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate03
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate04
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate05
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate12
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate13
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate25
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate35
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightOverlapCertificate45


/-!
# Exact compact Bianchi frame bounds

Together with the symmetric certificate, the tight certificate gives
the Schur bounds 801/500 and 291/100 on the literal full lattice.
Every orientation and every even shift is covered by the exact
coordinate-transport theorem and the eleven integer representatives.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def tightOverlapTable : Fin 6 → Fin 6 → ℤ :=
  ![![11358350408, 1025372352, 1025420888, 1025372352, 1025420888, 3416460],
    ![1025372352, 11358350408, 1025469568, 1025372352, 3416460, 1025420888],
    ![1025420888, 1025469568, 11358350408, 3416460, 1025372352, 1025420888],
    ![1025372352, 1025372352, 3416460, 11358350408, 1025469568, 1025469568],
    ![1025420888, 3416460, 1025372352, 1025469568, 11358350408, 1025469568],
    ![3416460, 1025420888, 1025420888, 1025469568, 1025469568, 11358350408]]

theorem tightOverlapAbs_table (p q : Fin 6) :
    sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) p q)=
      tightOverlapTable p q := by
  fin_cases p <;> fin_cases q
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 0)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 0 0 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 1)=1025372352
    rw [sumAbs_relativeOverlap_of_le _ 0 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 1)=1025372352
    exact tightOverlapAbs_0_1
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 2)=1025420888
    rw [sumAbs_relativeOverlap_of_le _ 0 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 2)=1025420888
    exact tightOverlapAbs_0_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 3)=1025372352
    rw [sumAbs_relativeOverlap_of_le _ 0 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 3)=1025372352
    exact tightOverlapAbs_0_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 4)=1025420888
    rw [sumAbs_relativeOverlap_of_le _ 0 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 4)=1025420888
    exact tightOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 0 5)=3416460
    rw [sumAbs_relativeOverlap_of_le _ 0 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 0)=1025372352
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 1 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 1)=1025372352
    exact tightOverlapAbs_0_1
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 1)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 1 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 2)=1025469568
    rw [sumAbs_relativeOverlap_of_le _ 1 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 2)=1025469568
    exact tightOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 3)=1025372352
    rw [sumAbs_relativeOverlap_of_le _ 1 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 3)=1025372352
    exact tightOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 4)=3416460
    rw [sumAbs_relativeOverlap_of_le _ 1 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 1 5)=1025420888
    rw [sumAbs_relativeOverlap_of_le _ 1 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 4)=1025420888
    exact tightOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 0)=1025420888
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 2 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 2)=1025420888
    exact tightOverlapAbs_0_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 1)=1025469568
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 2 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 2)=1025469568
    exact tightOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 2)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 2 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 3)=3416460
    rw [sumAbs_relativeOverlap_of_le _ 2 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 4)=1025372352
    rw [sumAbs_relativeOverlap_of_le _ 2 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 3)=1025372352
    exact tightOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 2 5)=1025420888
    rw [sumAbs_relativeOverlap_of_le _ 2 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 2 5)=1025420888
    exact tightOverlapAbs_2_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 0)=1025372352
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 3 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 3)=1025372352
    exact tightOverlapAbs_0_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 1)=1025372352
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 3 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 3)=1025372352
    exact tightOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 2)=3416460
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 3 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 3)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 3 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 4)=1025469568
    rw [sumAbs_relativeOverlap_of_le _ 3 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 2)=1025469568
    exact tightOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 3 5)=1025469568
    rw [sumAbs_relativeOverlap_of_le _ 3 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 3 5)=1025469568
    exact tightOverlapAbs_3_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 0)=1025420888
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 4 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 4)=1025420888
    exact tightOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 1)=3416460
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 4 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 2)=1025372352
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 4 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 3)=1025372352
    exact tightOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 3)=1025469568
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 4 3]
    rw [sumAbs_relativeOverlap_of_le _ 3 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 1 2)=1025469568
    exact tightOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 4)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 4 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 4 5)=1025469568
    rw [sumAbs_relativeOverlap_of_le _ 4 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 4 5)=1025469568
    exact tightOverlapAbs_4_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 0)=3416460
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 5 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 5)=3416460
    exact tightOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 1)=1025420888
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 5 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 4)=1025420888
    exact tightOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 2)=1025420888
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 5 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 2 5)=1025420888
    exact tightOverlapAbs_2_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 3)=1025469568
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 5 3]
    rw [sumAbs_relativeOverlap_of_le _ 3 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 3 5)=1025469568
    exact tightOverlapAbs_3_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 4)=1025469568
    rw [sumAbs_relativeOverlap_symm (faceTerms tightData) 5 4]
    rw [sumAbs_relativeOverlap_of_le _ 4 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 4 5)=1025469568
    exact tightOverlapAbs_4_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms tightData) 5 5)=11358350408
    rw [sumAbs_relativeOverlap_of_le _ 5 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms tightData) 0 0)=11358350408
    exact tightOverlapAbs_0_0

theorem tightFrameRowBound_lt (p : Fin 6) :
    frameRowBound (faceTerms tightData) p < (801/500 : ℚ) := by
  unfold frameRowBound
  simp only [tightOverlapAbs_table]
  fin_cases p <;> norm_num [tightOverlapTable,Fin.sum_univ_succ]

theorem tightFrameColumnBound_lt (q : Fin 6) :
    frameColumnBound (faceTerms tightData) q < (801/500 : ℚ) := by
  unfold frameColumnBound
  simp only [tightOverlapAbs_table]
  fin_cases q <;> norm_num [tightOverlapTable,Fin.sum_univ_succ]

theorem tightFrameGram_row_lt (S : Finset CoarseFace) (r : CoarseFace) :
    (∑ s ∈ S, |frameGram (faceTerms tightData) r s|) < (801/500 : ℚ) :=
  (frameGram_row_le _ S r).trans_lt (tightFrameRowBound_lt r.2)

theorem tightFrameGram_col_lt (S : Finset CoarseFace) (s : CoarseFace) :
    (∑ r ∈ S, |frameGram (faceTerms tightData) r s|) < (801/500 : ℚ) :=
  (frameGram_col_le _ S s).trans_lt (tightFrameColumnBound_lt s.2)

theorem tightFrameSynthesisEnergy_le (S : Finset CoarseFace) (v : CoarseFace→ℝ) :
    frameSynthesisEnergy (faceTerms tightData) S v ≤
      (801/500 : ℝ)*(∑ r ∈ S,v r^2) := by
  have h := frameSynthesisEnergy_le (faceTerms tightData) (801/500)
    (fun p => (tightFrameRowBound_lt p).le)
    (fun q => (tightFrameColumnBound_lt q).le) S v
  norm_num at h ⊢
  exact h

theorem tightFrameSynthesis_tsum_le (S : Finset CoarseFace) (v : CoarseFace→ℝ) :
    (∑' e : FaceZ4, (∑ r ∈ S, v r*(cochain (frameRowTerms (faceTerms tightData) r) 98304 e : ℝ))^2) ≤
      (801/500 : ℝ)*(∑ r ∈ S,v r^2) := by
  rw [←frameSynthesisEnergy_eq_tsum]
  exact tightFrameSynthesisEnergy_le S v

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
