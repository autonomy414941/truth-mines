/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FrameSchur
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate00
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate01
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate02
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate03
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate04
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate05
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate12
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate13
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate25
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate35
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricOverlapCertificate45


/-! # Exact all-orientation symmetric compact-frame Schur bound -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def symmetricOverlapTable : Fin 6 → Fin 6 → ℤ :=
  ![![11215320384, 4100724112, 4100965088, 4100724112, 4100965088, 446872870],
    ![4100724112, 11215320384, 4101206648, 4100724112, 446872870, 4100965088],
    ![4100965088, 4101206648, 11215320384, 446872870, 4100724112, 4100965088],
    ![4100724112, 4100724112, 446872870, 11215320384, 4101206648, 4101206648],
    ![4100965088, 446872870, 4100724112, 4101206648, 11215320384, 4101206648],
    ![446872870, 4100965088, 4100965088, 4101206648, 4101206648, 11215320384]]

theorem symmetricOverlapAbs_table (p q : Fin 6) :
    sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) p q)=
      symmetricOverlapTable p q := by
  fin_cases p <;> fin_cases q
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 0 0 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 1)=4100724112
    rw [sumAbs_relativeOverlap_of_le _ 0 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 1)=4100724112
    exact symmetricOverlapAbs_0_1
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 2)=4100965088
    rw [sumAbs_relativeOverlap_of_le _ 0 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 2)=4100965088
    exact symmetricOverlapAbs_0_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 3)=4100724112
    rw [sumAbs_relativeOverlap_of_le _ 0 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 3)=4100724112
    exact symmetricOverlapAbs_0_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 4)=4100965088
    rw [sumAbs_relativeOverlap_of_le _ 0 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 4)=4100965088
    exact symmetricOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 0 5)=446872870
    rw [sumAbs_relativeOverlap_of_le _ 0 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 0)=4100724112
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 1 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 1)=4100724112
    exact symmetricOverlapAbs_0_1
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 1)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 1 1 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 2)=4101206648
    rw [sumAbs_relativeOverlap_of_le _ 1 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 2)=4101206648
    exact symmetricOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 3)=4100724112
    rw [sumAbs_relativeOverlap_of_le _ 1 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 3)=4100724112
    exact symmetricOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 4)=446872870
    rw [sumAbs_relativeOverlap_of_le _ 1 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 1 5)=4100965088
    rw [sumAbs_relativeOverlap_of_le _ 1 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 4)=4100965088
    exact symmetricOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 0)=4100965088
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 2 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 2)=4100965088
    exact symmetricOverlapAbs_0_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 1)=4101206648
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 2 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 2)=4101206648
    exact symmetricOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 2)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 2 2 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 3)=446872870
    rw [sumAbs_relativeOverlap_of_le _ 2 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 4)=4100724112
    rw [sumAbs_relativeOverlap_of_le _ 2 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 3)=4100724112
    exact symmetricOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 2 5)=4100965088
    rw [sumAbs_relativeOverlap_of_le _ 2 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 2 5)=4100965088
    exact symmetricOverlapAbs_2_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 0)=4100724112
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 3 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 3)=4100724112
    exact symmetricOverlapAbs_0_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 1)=4100724112
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 3 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 3)=4100724112
    exact symmetricOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 2)=446872870
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 3 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 3)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 3 3 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 4)=4101206648
    rw [sumAbs_relativeOverlap_of_le _ 3 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 2)=4101206648
    exact symmetricOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 3 5)=4101206648
    rw [sumAbs_relativeOverlap_of_le _ 3 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 3 5)=4101206648
    exact symmetricOverlapAbs_3_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 0)=4100965088
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 4 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 4)=4100965088
    exact symmetricOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 1)=446872870
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 4 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 2)=4100724112
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 4 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 3)=4100724112
    exact symmetricOverlapAbs_1_3
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 3)=4101206648
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 4 3]
    rw [sumAbs_relativeOverlap_of_le _ 3 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 1 2)=4101206648
    exact symmetricOverlapAbs_1_2
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 4)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 4 4 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 4 5)=4101206648
    rw [sumAbs_relativeOverlap_of_le _ 4 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 4 5)=4101206648
    exact symmetricOverlapAbs_4_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 0)=446872870
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 5 0]
    rw [sumAbs_relativeOverlap_of_le _ 0 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 5)=446872870
    exact symmetricOverlapAbs_0_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 1)=4100965088
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 5 1]
    rw [sumAbs_relativeOverlap_of_le _ 1 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 4)=4100965088
    exact symmetricOverlapAbs_0_4
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 2)=4100965088
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 5 2]
    rw [sumAbs_relativeOverlap_of_le _ 2 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 2 5)=4100965088
    exact symmetricOverlapAbs_2_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 3)=4101206648
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 5 3]
    rw [sumAbs_relativeOverlap_of_le _ 3 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 3 5)=4101206648
    exact symmetricOverlapAbs_3_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 4)=4101206648
    rw [sumAbs_relativeOverlap_symm (faceTerms symmetricData) 5 4]
    rw [sumAbs_relativeOverlap_of_le _ 4 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 4 5)=4101206648
    exact symmetricOverlapAbs_4_5
  · change sumAbsNumerator (relativeOverlapNumerators (faceTerms symmetricData) 5 5)=11215320384
    rw [sumAbs_relativeOverlap_of_le _ 5 5 (by decide)]
    change sumAbsNumerator (overlapNumerators (faceTerms symmetricData) 0 0)=11215320384
    exact symmetricOverlapAbs_0_0

theorem symmetricFrameRowBound_lt (p : Fin 6) :
    frameRowBound (faceTerms symmetricData) p < (291/100 : ℚ) := by
  unfold frameRowBound
  simp only [symmetricOverlapAbs_table]
  fin_cases p <;> norm_num [symmetricOverlapTable,Fin.sum_univ_succ]

theorem symmetricFrameColumnBound_lt (q : Fin 6) :
    frameColumnBound (faceTerms symmetricData) q < (291/100 : ℚ) := by
  unfold frameColumnBound
  simp only [symmetricOverlapAbs_table]
  fin_cases q <;> norm_num [symmetricOverlapTable,Fin.sum_univ_succ]

theorem symmetricFrameGram_row_lt (S : Finset CoarseFace) (r : CoarseFace) :
    (∑ s ∈ S, |frameGram (faceTerms symmetricData) r s|) < (291/100 : ℚ) :=
  (frameGram_row_le _ S r).trans_lt (symmetricFrameRowBound_lt r.2)

theorem symmetricFrameGram_col_lt (S : Finset CoarseFace) (s : CoarseFace) :
    (∑ r ∈ S, |frameGram (faceTerms symmetricData) r s|) < (291/100 : ℚ) :=
  (frameGram_col_le _ S s).trans_lt (symmetricFrameColumnBound_lt s.2)

theorem symmetricFrameSynthesisEnergy_le (S : Finset CoarseFace) (v : CoarseFace→ℝ) :
    frameSynthesisEnergy (faceTerms symmetricData) S v ≤
      (291/100 : ℝ)*(∑ r ∈ S,v r^2) := by
  have h := frameSynthesisEnergy_le (faceTerms symmetricData) (291/100)
    (fun p => (symmetricFrameRowBound_lt p).le)
    (fun q => (symmetricFrameColumnBound_lt q).le) S v
  norm_num at h ⊢
  exact h

theorem symmetricFrameSynthesis_tsum_le (S : Finset CoarseFace) (v : CoarseFace→ℝ) :
    (∑' e : FaceZ4, (∑ r ∈ S, v r*(cochain (frameRowTerms (faceTerms symmetricData) r) 98304 e : ℝ))^2) ≤
      (291/100 : ℝ)*(∑ r ∈ S,v r^2) := by
  rw [←frameSynthesisEnergy_eq_tsum]
  exact symmetricFrameSynthesisEnergy_le S v

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
